import FiniteStep
import FromFourthLog

open Filter Asymptotics
open scoped Classical

/-- Compose the reduction with the finite proof and the fourth-logarithm implication.
The argument is the only remaining analytic input. The conclusion is spelled out. -/
theorem gapMomentToP0117 (moment :
    (fun N : ℕ => ∑ i ∈ Finset.range N,
      ((Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i : ℕ) : ℝ) ^ 2) =O[atTop]
        fun N : ℕ => (N : ℝ) * (Real.log N)^4) :
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun X : ℝ =>
          (Set.ncard {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
              ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)} : ℝ) / X)
        Filter.atTop (nhds 0) :=
  OMA.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R2.main
    OMA.solution (fourthLogSuffices moment)

#print axioms gapMomentToP0117
