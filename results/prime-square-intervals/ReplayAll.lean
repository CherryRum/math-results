import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check the transitive dependency closure and compare the declarations after a fresh kernel replay. -/
open Lean

def main (args : List String) : IO Unit := do
  let audit := args.contains "--audit"

  -- Adapted from goldbach-local/tools/legendre-certificates/RunTulsiReplay.lean
  let roots := [`Bridge]
  let targets := [`PrimeWidth.via_chebyshev, `OMA.solution, `OMA.S_oeis_a111213.main, `OMA.S_oeis_a111252.main,
    `SquareLabels.runs, `SquareLabels.many, `SquareLabels.widths]
  let required := [`LocalLegendre.RunAllStarts.longer, `RiemannZeta.GuthMaynard.guthMaynardLargeValues_native,
    `RiemannZeta.GuthMaynard.gmTraceKernel_poisson, `Nat.tendsto_card_prime_modEq_mul_log_div_atTop,
    `SquareLabels.densityOf, `SquareLabels.loss]
  let forbidden := [`Lean.ofReduceBool, `Lean.ofReduceNat, `RiemannHypothesis, `riemannHypothesis, `New.grh, `New.zeta_zeros_on_line]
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
  let cheb := [`LocalLegendre.RunAllStarts.longer,
    `RiemannZeta.GuthMaynard.guthMaynardLargeValues_native,
    `RiemannZeta.GuthMaynard.gmTraceKernel_poisson,
    `PrimeWidth.infinite_of_sparse, `PrimeWidth.sparse_from_longer,
    `PrimeWidth.count_or_witness, `PrimeWidth.many_widths, `Chebyshev.psi_ge]
  let paths := targets.map (fun n => (n, if n == `PrimeWidth.via_chebyshev then cheb else required))
  for (root, deps) in paths do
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
    if root == `PrimeWidth.via_chebyshev then
      for n in [`OMA.S_oeis_a111213.main, `OMA.S_oeis_a111252.main,
          `OMA.solution, `Nat.tendsto_card_prime_modEq_mul_log_div_atTop] do
        if seen.contains n then throw <| IO.userError s!"Unexpected dependency in Chebyshev proof: {n}"
      IO.println "Chebyshev proof checked without either OMA main proof or the PNT in progressions"
    if root == `OMA.solution then
      if seen.contains `OMA.S_oeis_a111252.main then throw <| IO.userError "Unexpected shortcut"
      for n in [`HilliardCheck.samePrime, `OMA.S_oeis_a111213.main] do
        unless seen.contains n do throw <| IO.userError s!"Missing independent step {n}"
      IO.println "Second derivation uses the equivalence and A111213, without the A111252 proof"
    for name in deps do
      unless seen.contains name do throw <| IO.userError s!"{root} does not use {name}"
    IO.println s!"Verified dependency chain of {root}"
  for n in required do
    unless data.contains n do throw <| IO.userError s!"Missing dependency {n}"
  for n in `sorryAx :: forbidden do
    if data.contains n then throw <| IO.userError s!"Unexpected dependency {n}"
  for n in (targets ++ required ++ cheb ++ forbidden ++ [`sorryAx]).eraseDups do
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
