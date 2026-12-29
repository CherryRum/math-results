import Conjectures.Goldbach.LocalLegendreRunShiftGridDivide

/-! A lower bound on the sum of absolute values forces a fourth moment on the entire grid. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunShiftGrid
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def fourth (u W : ℝ) (l r : ℕ) : ℝ :=
  ∑ j ∈ range (⌊W⌋₊+1), ‖plain l r (u+j)‖^4

theorem twice (J : Finset ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ J,f j)^4 ≤ (J.card:ℝ)^3 * ∑ j ∈ J,(f j)^4 := by
  have b := sq_sum_le_card_mul_sum_sq (s := J) (f := f)
  have c := sq_sum_le_card_mul_sum_sq (s := J) (f := fun j => (f j)^2)
  simp only [← pow_mul,show 2*2 = 4 by rfl] at c
  rw [show 4=2*2 by rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) b 2).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left c (sq_nonneg (J.card:ℝ))).trans_eq (by ring)

theorem lift_fourth {J : Finset ℕ} {V u W D : ℝ} {l r : ℕ}
    (v : 0 ≤ V) (w : ∀ j ∈ J,(j:ℝ) ≤ W)
    (h : J.card * V ≤ D * ∑ j ∈ J, ‖plain l r (u+j)‖) :
    J.card * V^4 ≤ D^4 * fourth u W l r := by
  have pos : 0 ≤ fourth u W l r := sum_nonneg fun _ _ => by positivity
  by_cases z : J.card = 0
  · simp only [z,Nat.cast_zero,zero_mul]
    positivity
  have jp : 0 < (J.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  apply le_of_mul_le_mul_left _ (pow_pos jp 3)
  let f := fun j : ℕ => ‖plain l r (u+j)‖
  have sub : J ⊆ range (⌊W⌋₊+1) :=
    fun j i => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (w _ i)))
  have d : (∑ j ∈ J,f j^4) ≤ fourth u W l r :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  calc
    _ = (J.card * V)^4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h 4
    _ = D^4 * (∑ j ∈ J,f j)^4 := mul_pow ..
    _ ≤ D^4 * ((J.card:ℝ)^3 * fourth u W l r) := mul_le_mul_of_nonneg_left
      ((twice J f).trans (mul_le_mul_of_nonneg_left d (by positivity))) (by positivity)
    _ = _ := by ring

#print axioms twice
#print axioms lift_fourth
end LocalLegendre.RunShiftGrid
