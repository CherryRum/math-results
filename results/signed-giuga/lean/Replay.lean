import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check the transitive dependency closure and compare the declarations after a fresh kernel replay. -/
open Lean

def main : IO Unit := do

  -- Adapted from goldbach-local/tools/legendre-certificates/RunTulsiReplay.lean
  let roots := [`Counting, `ConjectureLab.LehmerTotient.PolynomialCenters]
  let targets := [
    `Giuga.Divisor.squarefree,
    `Giuga.Divisor.numerator_mod,
    `Giuga.Divisor.numerator_coprime,
    `Giuga.Divisor.residue,
    `Giuga.Divisor.numerator_dvd,
    `Giuga.Divisor.cofactor_unique,
    `Giuga.Divisor.common_square,
    `Giuga.Divisor.numerator_ratio,
    `Giuga.Divisor.prefix_growth,
    `Giuga.Divisor.prefix_interval,
    `Giuga.Divisor.divisor_interval,
    `SignedGiuga.square_lift,
    `SignedGiuga.short_ordinate,
    `SignedGiuga.lift_determinant,
    `SignedGiuga.test_iff,
    `SignedGiuga.at_prime,
    `SignedGiuga.at_divisor,
    `SignedGiuga.signed_window,
    `SignedGiuga.signed_determinant,
    `SignedGiuga.integral_iff,
    `SignedGiuga.erdos_product,
    `SignedGiuga.erdos_test,
    `SignedGiuga.erdos_injective,
    `SignedGiuga.erdos_spacing,
    `SignedGiuga.S_mul,
    `SignedGiuga.tail_error,
    `SignedGiuga.ratio_unique,
    `SignedGiuga.recover,
    `SignedGiuga.spaced,
    `SignedGiuga.progression_count,
    `SignedGiuga.same_completion,
    `SignedGiuga.one_graph,
    `SignedGiuga.erdos_interval,
    `ConjectureLab.LehmerTotient.Graph.polynomial_divisor_count]
  let required := [`ConjectureLab.LehmerTotient.Graph.graph_vanishes,
    `ConjectureLab.LehmerTotient.Graph.graph_divisibility,
    `ConjectureLab.LehmerTotient.Graph.polynomial_centers,
    `Erdos313.erdos313Solutions, `Giuga.Divisor.Test]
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
