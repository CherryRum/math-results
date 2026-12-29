import Conjectures.Goldbach.LocalLegendreRunCurveBoxTotal

/-! Separate the oscillatory main term, the two short edges and the arithmetic discrepancy. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunCurveBox
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {l r h e q A B a b c D M : ℕ} {X Y : Finset ℕ} {v s : ℝ}
variable {V Q : ℝ}

structure Budget (l r M h B : ℕ) (v s V Q : ℝ) : Prop where
  frame : Frame l r M h B v s
  big : 200 ≤ s
  one : 1 ≤ V
  short : (M:ℝ) ≤ s^3*l
  drift : (M:ℝ)*speed l h v ≤ s^9*V
  positive : 0 < Q
  low : (B:ℝ)*Q ≤ M
  high : (M:ℝ) ≤ 2*B*Q

variable (g : Budget l r M h B v s V Q)
include g

theorem Budget.main :
    mainCost l M h B v ≤ period M h v + 5*s^9*V*B := by
  have f := g.frame
  have x : 1 ≤ s := f.smooth.one
  have z : 1 ≤ V := g.one
  have j : 1 ≤ (B:ℝ) := by exact_mod_cast f.arc.pos.trans f.stride
  have p : 0 < (l:ℝ) := by exact_mod_cast show 0 < l from (f.arc.pos.trans f.arc.low)
  have n : 1 ≤ s^9*V*B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ x) z) j
  have k : (M:ℝ)/l ≤ s^9*V := by
    apply ((div_le_iff₀ p).mpr g.short).trans
    exact (pow_le_pow_right₀ x (show 3 ≤ 9 by decide)).trans
      (le_mul_of_one_le_right (by positivity) z)
  have y := mul_le_mul_of_nonneg_right k (Nat.cast_nonneg B)
  have w := mul_le_mul_of_nonneg_right g.drift (Nat.cast_nonneg B)
  rw [mainCost, mul_comm (B:ℝ) (M:ℝ), mul_div_right_comm]
  linarith only [n,y,w]

theorem Budget.second : fluct l M h v ≤ 6*s^9*V := by
  have t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 9) g.frame.smooth.one) g.one
  unfold fluct
  linarith only [t,g.drift]

theorem Budget.coeffs :
    256*s^4 ≤ s^20 ∧ 40*s^13 ≤ s^20 ∧ 480*s^15 ≤ s^20 := by
  have x : 1 ≤ s := g.frame.smooth.one
  have u : 480 ≤ s^2 := by nlinarith only [g.big]
  refine ⟨?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (show 256 ≤ s^2 by linarith) (by positivity : 0 ≤ s^4)).trans
      (by rw [←pow_add]; exact pow_le_pow_right₀ x (by decide))
  · exact (mul_le_mul_of_nonneg_right (show 40 ≤ s^2 by linarith) (by positivity : 0 ≤ s^13)).trans
      (by rw [←pow_add]; exact pow_le_pow_right₀ x (by decide))
  exact (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ s^15)).trans
    (by rw [←pow_add]; exact pow_le_pow_right₀ x (by decide))

#print axioms Budget.main
#print axioms Budget.second
#print axioms Budget.coeffs
end LocalLegendre.RunCurveBox
