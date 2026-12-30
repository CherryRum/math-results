import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check the transitive dependency closure and compare the declarations after a fresh kernel replay. -/
open Lean

def main : IO Unit := do

  -- Adapted from the Toad maxima replay driver and the local RunTulsiReplay.lean.
  let roots := [`Stability, `Unavoidable, `Andrica]
  let targets := [
    `ToadExtremal.defect_iff,
    `ToadExtremal.balance,
    `ToadExtremal.lower,
    `ToadExtremal.exact_failures,
    `ToadExtremal.canonical,
    `ToadExtremal.force,
    `ToadExtremal.profile,
    `ToadExtremal.minimizes,
    `ToadExtremal.minimum_defect,
    `ToadExtremal.minimum_count,
    `ToadExtremal.legendre_iff,
    `ToadExtremal.enough_of_square,
    `ToadExtremal.model_props,
    `ToadExtremal.window_forced,
    `ToadExtremal.least_window,
    `ToadExtremal.model_profile,
    `ToadExtremal.model_minimizes,
    `ToadExtremal.minimum_weight,
    `ToadExtremal.prime_iff,
    `ToadExtremal.slack,
    `ToadExtremal.two_holes,
    `ToadExtremal.penalty,
    `ToadExtremal.forced_prefix,
    `ToadExtremal.optimal_iff,
    `ToadExtremal.unavoidable,
    `ToadExtremal.sharp_at_six,
    `ToadExtremal.radius_bounds,
    `ToadExtremal.radius_range,
    `ToadExtremal.root_cutoff,
    `ToadExtremal.andrica_iff,
    `ToadExtremal.adjacent_iff]
  let required := [`LocalLegendre.RunImotojima.identity,`LocalLegendre.RunHahajima.identity]
  let forbidden := [`Lean.ofReduceBool,`Lean.ofReduceNat,`RiemannHypothesis,`riemannHypothesis,
    `New.grh,`PrimeGaps.realWeil_of_RH,`OMA.solution]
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
