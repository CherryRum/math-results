import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check the transitive dependency closure and compare the declarations after a fresh kernel replay. -/
open Lean

def main (args : List String) : IO Unit := do
  let audit := args.contains "--audit"

  let ns := `LocalLegendre.RunNori
  let h2 := args.contains "--h2"
  let roots := if h2 then [`H2] else [`P0117]
  let targets := if h2 then [`h2UnderRH, `h2WithExternalRH] else
    [`ShortIntervals.underRH, `OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117.main]
  let analysis := [`PrimeGaps.RealWeil.translate_sum,`PrimeGaps.Test.shifted_q,
    `PrimeGaps.PositiveSide.gap_inv,`PrimeGaps.PositiveSide.angular_series,
    `PrimeGaps.gammaControl,`PrimeGaps.PositiveSide.gammaSeries,
    `PrimeGaps.PositiveSide.formula,
    `PrimeGaps.Fourier.smooth_ft,`PrimeGaps.Fourier.conj_ft_even,
    `LocalLegendre.RunClove.poles_only,`LocalLegendre.RunClove.diagonal,
    `LocalLegendre.RunTulsi.gram,`LocalLegendre.RunTulsi.bessel,
    `LocalLegendre.RunTulsi.uniform_diag,`LocalLegendre.RunTulsi.permute]
  let body := analysis ++ [`Chebyshev.psi_sub_theta_le_mul_sqrt,
    `Chebyshev.psi_sub_theta_eq_sum_not_prime] ++
    ([`total_width,`volume_bound,`pair_estimate,`frame,`detect,`signal,
    `budget,`chosen,`summed,`triangle_scaled,`recover,`step,`telescope,
    `integrated,`total_atoms,`net,`bill_limit,`stage].map (ns ++ ·))
  let applied := body ++ [`PrimeGaps.realWeil_of_RH,`Zeta23.WeilEF.EF_lit_zeta,`riemannHypothesis]
  let norm := applied ++ ([`coarse,`scales,`affordable,`normalized].map (ns ++ ·))
  let whole := norm ++ [`Nat.exists_prime_lt_and_le_two_mul] ++
    ([`relative,`length_bound,`shell_bound,`double,`high,`low,`all_x,`global_bound].map (ns ++ ·))
  let prime := whole ++ ([`packed,`prime_sum,`prime_bound].map (ns ++ ·))
  let idx := prime ++ [`Nat.isEquivalent_primeCounting] ++ ([`count_limit,`nth_limit,`indexed].map (ns ++ ·))
  let required := idx ++ [ns ++ `cramer]
  let forbidden := [`Lean.ofReduceBool,`PrimeGaps.arithmetic_cost,
    `PrimeGaps.gapProved,`PrimeGaps.Fourier.certified_witness,`PrimeGaps.Rosser.short,
    `PrimeGaps.Fourier.round_witness,`LocalLegendre.RunTong.gap_limit,
    `LocalLegendre.RunTong.majorize,`LocalLegendre.RunThyme.packing,`LocalLegendre.RunThyme.joint,
    `LocalLegendre.RunClove.uniform,`LocalLegendre.RunClove.sharp,`LocalLegendre.RunClove.few,
    `LocalLegendre.RunTulsi.budget,`LocalLegendre.RunTulsi.sharp,`LocalLegendre.RunKombu.moment,`PrimeGaps.Wings.high_small]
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
  let paths := if h2 then
    [(`h2UnderRH, [`fourthLogSuffices, `PrimeGaps.realWeil_of_RH, ns ++ `cramer]),
     (`h2WithExternalRH, required ++ [`h2UnderRH, `fourthLogSuffices])]
  else
    [(`ShortIntervals.underRH, [`ShortIntervals.count, `ShortIntervals.ofMoment, `PrimeGaps.realWeil_of_RH, ns ++ `cramer]),
     (`OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117.main,
    required ++ [`ShortIntervals.count, `ShortIntervals.ofMoment, ns ++ `applied_cramer])]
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
    if root == `ShortIntervals.underRH || root == `h2UnderRH then
      for n in [`riemannHypothesis, ns ++ `applied_cramer] do
        if seen.contains n then throw <| IO.userError s!"Conditional proof used {n}"
      IO.println "The conditional step does not import the proof of RH in its dependency closure"
    for name in deps do
      unless seen.contains name do throw <| IO.userError s!"{root} does not use {name}"
    IO.println s!"Verified dependency chain of {root}"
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
