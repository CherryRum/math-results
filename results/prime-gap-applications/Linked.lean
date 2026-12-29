import GapConsequences
import RunNoriApplied
import RunAkkeshiApplied

/-!
# The three applications using the external RH term

The catalogue names and statement types follow Formal Conjectures.
Copyright 2026 The Formal Conjectures Authors, Apache-2.0.
The imported analytic estimates use the upstream declaration riemannHypothesis.
-/

open Filter Real Asymptotics GapConsequences

namespace Erdos233

theorem erdos_233.variants.upper_bound_unconditional :
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) =O[atTop] fun N => N * (log N)^4 :=
  LocalLegendre.RunNori.applied_cramer

#print axioms erdos_233.variants.upper_bound_unconditional
end Erdos233

namespace CramerConjecture

private theorem fourthLog : FourthLog := by
  unfold FourthLog moment
  simpa only [Nat.cast_sum, Nat.cast_pow] using Erdos233.erdos_233.variants.upper_bound_unconditional

theorem gap_above_half (a : ℝ) (ha : 1/2 < a) :
    ∀ᶠ n : ℕ in atTop, (primeGap n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ)^a :=
  GapConsequences.gap_above_half fourthLog a ha

theorem cramer_conjecture.variants.baker_harman_pintz :
    (fun n : ℕ => (primeGap n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) ^ (0.525 : ℝ)) :=
  bhp_of_fourthLog fourthLog

#print axioms gap_above_half
#print axioms cramer_conjecture.variants.baker_harman_pintz
end CramerConjecture

namespace Erdos462

theorem composite_estimate : CompositeEstimate :=
  fun _ hp => LocalLegendre.RunAkkeshi.improvement hp

theorem erdos_462 :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c ≤ ∑ n ∈ Finset.Icc x
        ⌊(x : ℝ) + C * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n :=
  erdos462_of_composites composite_estimate

#print axioms erdos_462
end Erdos462
