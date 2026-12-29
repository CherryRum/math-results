import GapConsequences
import RunAkkeshiRate
import RunNoriCramer
import WeilUnderRH

/-!
# The analytic bridge with an explicit RH argument

This file uses the analytic development but no proof of RH.
-/

namespace GapConsequences.UnderRH
open Filter Real Asymptotics

theorem indexed (h : RiemannHypothesis) :
    ∀ B : ℝ, 7/12 < B → ∀ᶠ N : ℕ in atTop, moment N < B*N*(log N)^4 :=
  fun _ hB => LocalLegendre.RunNori.indexed (PrimeGaps.realWeil_of_RH h) hB

theorem erdos233_fourthLog (h : RiemannHypothesis) :
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) =O[atTop] fun N => N * (log N)^4 := by
  have q := fourthLog_of_indexed (indexed h)
  unfold FourthLog moment at q
  simpa only [Nat.cast_sum, Nat.cast_pow] using q

theorem bhp (h : RiemannHypothesis) :
    (fun n : ℕ => (primeGap n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) ^ (0.525 : ℝ)) :=
  bhp_of_fourthLog (fourthLog_of_indexed (indexed h))

theorem compositeEstimate (h : RiemannHypothesis) : CompositeEstimate :=
  fun _ hp => LocalLegendre.RunAkkeshi.vanishing (PrimeGaps.realWeil_of_RH h) hp

theorem erdos462 (h : RiemannHypothesis) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c ≤ ∑ n ∈ Finset.Icc x
        ⌊(x : ℝ) + C * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n :=
  erdos462_of_composites (compositeEstimate h)

#print axioms erdos233_fourthLog
#print axioms bhp
#print axioms erdos462

end GapConsequences.UnderRH
