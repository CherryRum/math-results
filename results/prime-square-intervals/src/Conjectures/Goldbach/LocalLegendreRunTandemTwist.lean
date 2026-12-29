import Conjectures.Goldbach.LocalLegendreRunTandemMean
import AnalyticNumberTheory.PrimeDistribution.DirichletPolynomialSampling

/-! Translation and weighting of a Dirichlet polynomial commute with logarithmic derivatives. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunTandem
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}

open Complex (I)

def twist (a : ℕ → ℂ) (c u : ℝ) (n : ℕ) := (√c:ℂ)*(a n*(n:ℂ)^(-((u:ℂ)*I)))
def logs (a : ℕ → ℂ) (k n : ℕ) := a n * (-Complex.log n)^k
def level (a : ℕ → ℂ) (P k : ℕ) (u t : ℝ) :=
  ‖dirichletPoly (logs a k) P ((u:ℂ)+(t:ℂ)*I)‖^2

theorem twist_eval (a : ℕ → ℂ) (c u : ℝ) (P : ℕ) (z : ℂ) :
    dirichletPoly (twist a c u) P z = (√c:ℂ)*dirichletPoly a P (z+u*I) := by
  unfold dirichletPoly
  rw [mul_sum]
  apply sum_congr rfl
  intro n i
  have p : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp i).1)
  unfold twist
  rw [mul_assoc,mul_assoc,←Complex.cpow_add _ _ p,show -((u:ℂ)*I) + -z = -(z+u*I) by ring]

theorem twist_norm (a : ℕ → ℂ) (p : 0 ≤ v) (u : ℝ) (P : ℕ) (z : ℂ) :
    ‖dirichletPoly (twist a v u) P z‖^2 = v*‖dirichletPoly a P (z+u*I)‖^2 := by
  rw [twist_eval,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (sqrt_nonneg _),Real.sq_sqrt p]

theorem twist_integral (a : ℕ → ℂ) (p : 0 ≤ v) (u t : ℝ) (P k : ℕ) (H : ℝ) :
    (∫ x in (0:ℝ)..H,level (twist a v t) P k u x) =
      v * ∫ x in t..(t+H),level a P k u x := by
  have g : logs (twist a v t) k = twist (logs a k) v t := by
    ext n : 1
    unfold logs twist
    ring
  have e (x : ℝ) : level (twist a v t) P k u x = v*level a P k u (t+x) := by
    unfold level
    rw [g,twist_norm _ p,Complex.ofReal_add]
    congr 4
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_left (level a P k u),
    add_zero]

#print axioms twist_eval
#print axioms twist_norm
#print axioms twist_integral
end LocalLegendre.RunTandem
