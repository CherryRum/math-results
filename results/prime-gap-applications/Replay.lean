import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check the transitive dependency closure and compare the declarations after a fresh kernel replay. -/
open Lean

def main (args : List String) : IO Unit := do
  let audit := args.contains "--audit"

  let small := args.contains "--standalone"
  let roots := if small then [`GapConsequences] else [`UnderRH, `Linked]
  let basic := [`GapConsequences.fourthLog_of_indexed, `GapConsequences.gap_of_small_moment,
    `GapConsequences.gap_above_half, `GapConsequences.bhp_of_fourthLog,
    `GapConsequences.composite_lower, `GapConsequences.erdos462_of_composites]
  let conds := [`GapConsequences.UnderRH.erdos233_fourthLog, `GapConsequences.UnderRH.bhp,
    `GapConsequences.UnderRH.erdos462]
  let applied := [`Erdos233.erdos_233.variants.upper_bound_unconditional,
    `CramerConjecture.cramer_conjecture.variants.baker_harman_pintz,
    `CramerConjecture.gap_above_half, `Erdos462.erdos_462]
  let targets := if small then basic else basic ++ conds ++ applied
  let required := if small then [`primeGap, `Nat.add_two_le_nth_prime]
    else [`primeGap, `Nat.add_two_le_nth_prime, `LocalLegendre.RunNori.indexed,
      `LocalLegendre.RunAkkeshi.vanishing, `PrimeGaps.realWeil_of_RH, `riemannHypothesis,
      `LocalLegendre.RunNori.applied_cramer, `LocalLegendre.RunAkkeshi.improvement]
  let forbidden := [`Lean.ofReduceBool, `Lean.ofReduceNat] ++
      (if small then [`riemannHypothesis, `RiemannHypothesis, `PrimeGaps.realWeil_of_RH] else [])
  unless targets.eraseDups.length == targets.length do throw <| IO.userError "Repeated theorem"
  initSearchPath (← findSysroot)
  let source ← importModules (roots.toArray.map fun root => {module := root}) {}
  let mut data : Std.HashMap Name ConstantInfo := {}
  let mut links : Std.HashMap Name (List Name) := {}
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
    links := links.insert n used
    for m in used do
      if !data.contains m then todo := m :: todo
  -- Check each path from its own conclusion, independently of sibling theorems.
  for root in targets do
    let mut visit := [root]
    let mut seen : NameSet := {}
    while !visit.isEmpty do
      let name := visit.head!
      visit := visit.tail!
      if seen.contains name then continue
      seen := seen.insert name
      let some direct := links[name]? | throw <| IO.userError s!"Outside closure: {name}"
      for m in direct do
        if !seen.contains m then visit := m :: visit
    let needsProof := applied.contains root
    if seen.contains `riemannHypothesis != needsProof then
      throw <| IO.userError s!"Unexpected RH term dependency of {root}"
    if seen.contains `PrimeGaps.realWeil_of_RH == basic.contains root then
      throw <| IO.userError s!"Unexpected analytic dependency of {root}"
    if basic.contains root && seen.contains `RiemannHypothesis then
      throw <| IO.userError s!"Unexpected RH statement in {root}"
    IO.println s!"{root} uses upstream RH term: {needsProof}"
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
