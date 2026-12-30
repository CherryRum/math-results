import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check the transitive dependency closure and compare the declarations after a fresh kernel replay. -/
open Lean

def main : IO Unit := do

  -- Adapted from goldbach-local/tools/legendre-certificates/RunTulsiReplay.lean
  let roots := [`AllDivisors, `Exchange, `Gap, `Classification, `Roots, `Critical, `FullWeights]
  let targets := [
    `ReciprocalLaw.S_mul,
    `ReciprocalLaw.numerator_ratio,
    `ReciprocalLaw.numerator_coprime,
    `ReciprocalLaw.S_den,
    `ReciprocalLaw.S_num,
    `ReciprocalLaw.S_injective,
    `ReciprocalLaw.separation,
    `ReciprocalLaw.S_sub_mul,
    `ReciprocalLaw.separation_mul,
    `ReciprocalLaw.unique_factor,
    `ReciprocalLaw.unique_in_interval,
    `ReciprocalLaw.total,
    `ReciprocalLaw.mass_formula,
    `ReciprocalLaw.erase_weight,
    `ReciprocalLaw.weight_gap,
    `ReciprocalLaw.totient_lower,
    `ReciprocalLaw.middle_factor,
    `ReciprocalLaw.weighted_recovery,
    `ReciprocalLaw.large_mass,
    `ReciprocalLaw.half_peak,
    `ReciprocalLaw.all_divisors,
    `ReciprocalLaw.score_bound,
    `ReciprocalLaw.image_totient,
    `ReciprocalLaw.multiples_totient,
    `ReciprocalLaw.missing_totient,
    `ReciprocalLaw.exchange_lt,
    `ReciprocalLaw.exchange_bound,
    `ReciprocalLaw.exchange,
    `ReciprocalLaw.exchange_all,
    `ReciprocalLaw.exchange_exact,
    `ReciprocalLaw.complement_split,
    `ReciprocalLaw.small_mass,
    `ReciprocalLaw.exchange_surplus,
    `ReciprocalLaw.exchange_sharp,
    `ReciprocalLaw.odd_squares,
    `ReciprocalLaw.finite_odd_squares,
    `ReciprocalLaw.finite_odd_gap,
    `ReciprocalLaw.finite_even_gap,
    `ReciprocalLaw.scaled_S,
    `ReciprocalLaw.odd_gap_strong,
    `ReciprocalLaw.odd_gap,
    `ReciprocalLaw.even_gap,
    `ReciprocalLaw.selection_bounds,
    `ReciprocalLaw.selection_gap,
    `Peak.right_loss,
    `Peak.zero_left,
    `Peak.alternatives,
    `Peak.overlap,
    `Peak.two_maxima,
    `Peak.touching,
    `Peak.fibre_bound,
    `Peak.collision_gain,
    `Peak.strict_prefix,
    `Peak.strict_approx,
    `Peak.power_continuous,
    `Peak.roots_below,
    `Peak.collision_35,
    `Peak.mem_primesBetween,
    `Peak.root_certificate,
    `Peak.root_sum,
    `Peak.squares_certificate,
    `Peak.fourth_pow,
    `Peak.third_lt_half,
    `Peak.root_lower,
    `Peak.root_margin,
    `Peak.critical_lower,
    `Peak.small_tail,
    `Peak.small_tail_primes,
    `Peak.pair_tail,
    `Peak.large_tail,
    `Peak.prime_tail_square,
    `Peak.prime_tail_real,
    `Peak.third_bound,
    `Peak.third_tail,
    `Peak.third_tail_exists,
    `Peak.tail_antitone,
    `Peak.threshold_lower,
    `Peak.prime_tail_exists,
    `Peak.OddWeights.telescope,
    `Peak.OddWeights.odd_weight_bound,
    `Peak.OddWeights.multiple_weight_bound,
    `Peak.OddWeights.fibre_estimates,
    `Peak.OddWeights.full_weight_bound]
  let required := [`ReciprocalLaw.S, `ReciprocalLaw.mass, `ReciprocalLaw.score,
    `Peak.OddWeights.weight, `Peak.window, `Peak.scaledRoot, `Peak.primesBetween]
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
