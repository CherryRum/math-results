import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check the transitive dependency closure and compare the declarations after a fresh kernel replay. -/
open Lean

def main : IO Unit := do

  -- Adapted from goldbach-local/tools/legendre-certificates/RunTulsiReplay.lean
  let roots := [`Scale, `Explicit, `RealWindow]
  let targets := [
    `NearInteger.dyadic,
    `NearInteger.positive_count,
    `NearInteger.separation_mod,
    `NearInteger.unique_factor,
    `NearInteger.encode,
    `NearInteger.concentration,
    `NearInteger.fourth_power,
    `Weighted.prime_part,
    `Weighted.trivial_level,
    `Weighted.resonant_iff,
    `Weighted.one_iff,
    `Weighted.unbounded_iff,
    `Weighted.unit_case,
    `NearInteger.separated,
    `NearInteger.long_enough,
    `NearInteger.next_bound,
    `NearInteger.extend_cover,
    `NearInteger.initial,
    `NearInteger.erase_factor,
    `RationalTarget.reduced_iff,
    `RationalTarget.divisor_target_iff,
    `RationalTarget.split_active,
    `RationalWindow.separated,
    `RationalWindow.long_enough,
    `RationalWindow.next_bound,
    `RationalWindow.initial,
    `RationalWindow.erase_factor,
    `RationalWindow.unique_factor,
    `RationalWindow.encode,
    `RationalWindow.concentration,
    `RationalWindow.rational_count,
    `RationalWindow.off_support,
    `RealWindow.threshold,
    `RealWindow.clean_core,
    `RealWindow.core_close,
    `RealWindow.window,
    `RealWindow.unique_factor,
    `RealWindow.encode,
    `RealWindow.concentration,
    `RealWindow.real_count,
    `RealWindow.unique_core,
    `RealWindow.dichotomy,
    `NearInteger.large_window,
    `Weighted.restrict_num,
    `Weighted.restrict_good,
    `Weighted.at_p,
    `Weighted.universal_shift,
    `Weighted.graph,
    `Weighted.cofactor,
    `Weighted.common_modulus,
    `Weighted.count,
    `NearInteger.two_primes,
    `NearInteger.classify_zero,
    `NearInteger.pair_small,
    `NearInteger.positive_level,
    `NearInteger.sandwich,
    `NearInteger.below_two,
    `Weighted.prime_support,
    `Weighted.support_sq,
    `Weighted.support_div,
    `Weighted.support_coprime,
    `Weighted.remove_primes,
    `Weighted.good_iff,
    `Weighted.split,
    `Weighted.scalar_coprime,
    `Weighted.denominator]
  let required := [`Giuga.Divisor.numerator_coprime, `SignedGiuga.S, `NearInteger.Close,
    `NearInteger.Pair, `NearInteger.errorBound, `Weighted.Good, `Weighted.active]
  let forbidden := [`Lean.ofReduceBool, `Lean.ofReduceNat, `RiemannHypothesis, `riemannHypothesis]
  unless targets.eraseDups.length == targets.length do throw <| IO.userError "Repeated theorem"
  initSearchPath (← findSysroot)
  let source ← importModules (roots.toArray.map fun root => {module := root}) {}
  let mut data : Std.HashMap Name ConstantInfo := {}
  let mut todo := targets
  let mut assumptions : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if data.contains n then continue
    let some info := source.find? n | throw <| IO.userError s!"Missing {n}"
    if info.isUnsafe || info.isPartial then throw <| IO.userError s!"Non-total declaration {n}"
    data := data.insert n info
    if let .axiomInfo _ := info then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unapproved axiom {n}"
      assumptions := assumptions.insert n
    if let .inductInfo i := info then
      for m in i.all do
        if !data.contains m then todo := m :: todo
    let used := info.getUsedConstantsAsSet.toList
    for m in used do
      if !data.contains m then todo := m :: todo
  for n in required do
    unless data.contains n do throw <| IO.userError s!"Missing dependency {n}"
  for n in `sorryAx :: forbidden do
    if data.contains n then throw <| IO.userError s!"Unexpected dependency {n}"
  for n in (targets ++ required ++ forbidden ++ [`sorryAx]).eraseDups do
    IO.println s!"{n} {data.contains n}"
  IO.println s!"Dependency closure of {targets.length} targets, {data.size} declarations"
  IO.println s!"Axioms {assumptions.toList}"
  (← IO.getStdout).flush
  -- As in LeanChecker.checkExport, adding Quot also generates its three operations.
  let ops := [`Quot.mk, `Quot.lift, `Quot.ind]
  let input := ops.foldl (fun d n => d.erase n) data
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay input
  for (n, expected) in data do
    let some actual := checked.find? n | throw <| IO.userError s!"Not replayed: {n}"
    unless actual == expected do throw <| IO.userError s!"Mismatch: {n}"
  IO.println s!"Empty kernel replay and declaration comparison passed for {data.size} entries"
