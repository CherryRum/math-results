import Step
import Bridge

/-! Composing the finite count with the fourth-logarithm input. -/
open Filter Asymptotics Finset
open scoped Classical

theorem fourthLog_to_emptySquares
    (moment : (fun N : ℕ => ∑ i ∈ range N,
      ((Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i : ℕ) : ℝ)^2) =O[atTop]
        fun N : ℕ => (N : ℝ) * (Real.log N)^4) :
    ∀ᶠ t : ℕ in atTop, ((range (t^4+1)).filter (fun k : ℕ =>
      ¬∃ p : ℕ, p.Prime ∧ k^2 < p ∧ p < (k+1)^2)).card ≤ t^3 :=
  OMA.R_oeis_a111213_R2_H1_R1.main OMA.solution (eighthPowers_of_fourthLog moment)

#print axioms fourthLog_to_emptySquares
