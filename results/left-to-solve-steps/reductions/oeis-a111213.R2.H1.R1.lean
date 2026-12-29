import OMAReductions.R_oeis_a111213_R2
import Mathlib

-- Credit: @CherryRum
/-
# Empty square intervals from a prime-gap moment estimate

Write M(B) for the sum of squares of the first B consecutive prime gaps.
If an empty interval (k^2, (k+1)^2) has k at least r, it contributes
2r disjoint integer positions within a gap of length at least 2r.
This gives the finite inequality H1, even if several consecutive intervals
are empty. H2 is an analytic input on M, left as a separate hypothesis.
The parent reduction by @vick33 mentions Bazzanella's exceptional-set
estimate. Here the input concerns consecutive gaps instead.
-/

namespace OMA.R_oeis_a111213_R2_H1_R1

open Finset Filter Asymptotics
open scoped Classical

/-- A finite estimate valid for every integer cutoff N. -/
def H1 : Prop :=
  ∀ N r : ℕ, 2 ≤ r →
    ((range (N + 1)).filter (fun k : ℕ =>
      ¬ ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2)).card * (2 * r) ^ 2 ≤
    r * (2 * r) ^ 2 +
      ∑ i ∈ range (N ^ 2), (Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i) ^ 2

/-- The little-o bound along eighth powers. -/
def H2 : Prop :=
  (fun t : ℕ => ((∑ i ∈ range (t ^ 8),
    (Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i) ^ 2 : ℕ) : ℝ))
      =o[atTop] fun t : ℕ => (t : ℝ) ^ 9

open Real in
set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_oeis_a111213_R2.H1 := by
  intro count moment
  unfold H2 at moment
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    moment.bound (show (0 : ℝ) < 1/4 by norm_num)] with t ht hm
  let M := ∑ i ∈ range (t ^ 8), (Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i) ^ 2
  let E := ((range (t ^ 4 + 1)).filter (fun k : ℕ =>
    ¬ ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2)).card
  let r := (t ^ 3 + 1) / 2
  have ht3 : 8 ≤ t ^ 3 := by
    simpa using Nat.pow_le_pow_left ht 3
  have hr : 2 ≤ r := by dsimp [r]; omega
  have low : t ^ 3 ≤ 2 * r := by dsimp [r]; omega
  have high : 4 * r ≤ 3 * t ^ 3 := by dsimp [r]; omega
  have h := count (t ^ 4) r hr
  rw [show (t ^ 4) ^ 2 = t ^ 8 by ring] at h
  change E * (2 * r) ^ 2 ≤ r * (2 * r) ^ 2 + M at h
  change ‖(M : ℝ)‖ ≤ 1/4 * ‖(t : ℝ) ^ 9‖ at hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ (t : ℝ) ^ 9)] at hm
  have hm4 : 4 * M ≤ t ^ 9 := by
    exact_mod_cast (show 4 * (M : ℝ) ≤ (t : ℝ) ^ 9 by linarith)
  have hm' : 4 * M ≤ t ^ 3 * (2 * r) ^ 2 := calc
    _ ≤ t ^ 9 := hm4
    _ = t ^ 3 * (t ^ 3) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2)
  have block : E * (2 * r) ^ 2 ≤ t ^ 3 * (2 * r) ^ 2 := by
    have := Nat.mul_le_mul_right ((2 * r) ^ 2) high
    nlinarith only [this, h, hm']
  exact Nat.le_of_mul_le_mul_right block (by positivity)

end OMA.R_oeis_a111213_R2_H1_R1
