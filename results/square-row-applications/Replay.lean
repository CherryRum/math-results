import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check the transitive dependency closure and compare the declarations after a fresh kernel replay. -/
open Lean

def main (args : List String) : IO Unit := do
  let audit := args.contains "--audit"

  -- Adapted from goldbach-local/tools/legendre-certificates/RunTulsiReplay.lean
  let roots := [`PairRows]
  let targets := [`RichLabels.many, `RichLabels.block,
    `RichLabels.quantitative, `Nearest.nearest, `Nearest.bound,
    `Nearest.estimate, `Nearest.simultaneous, `Nearest.witnesses,
    `Nearest.restricted, `Nearest.all_primes, `Nearest.upper_limit,
    `Nearest.lower_limit, `Nearest.no_limit, `Nearest.uniform_count,
    `HilliardMonotone.upper_endpoint, `HilliardMonotone.pi_difference, `HilliardMonotone.triple_bound,
    `HilliardMonotone.window, `HilliardMonotone.infinitely_many, `HilliardMonotone.refutation,
    `HilliardMonotone.log_window, `HalfRows.a069160_asymptotic, `HalfRows.a069160_empty,
    `HalfRows.three_intervals, `HalfRows.four_bisections, `SquareLabels.uniformVacancies,
    `PairRows.density, `PairRows.strong, `PairRows.weak_brocard,
    `RichLabels.same_statement]
  let required := [`LocalLegendre.Hybrid.abundant_bound, `LabelCount.bandLimit, `RichLabels.many,
    `LocalLegendre.Hybrid.local_bounds, `RichLabels.supply, `RichLabels.block,
    `ConjectureLab.rows_lower_bound, `LocalLegendre.Hybrid.square_gap_bound, `Nearest.count_block]
  let forbidden := [`OMA.solution, `OMA.S_oeis_a111252.main, `OMA.S_oeis_a111213.main, `LocalLegendre.RunAllStarts.longer,
    `RiemannZeta.GuthMaynard.guthMaynardLargeValues_native, `Lean.ofReduceBool, `Lean.ofReduceNat,
    `RiemannHypothesis, `riemannHypothesis]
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
  if audit then return
  -- As in LeanChecker.checkExport, adding Quot also generates its three operations.
  let ops := [`Quot.mk, `Quot.lift, `Quot.ind]
  let input := ops.foldl (fun d n => d.erase n) data
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay input
  for (n, expected) in data do
    let some actual := checked.find? n | throw <| IO.userError s!"Not replayed: {n}"
    unless actual == expected do throw <| IO.userError s!"Mismatch: {n}"
  IO.println s!"Empty kernel replay and declaration comparison passed for {data.size} entries"
