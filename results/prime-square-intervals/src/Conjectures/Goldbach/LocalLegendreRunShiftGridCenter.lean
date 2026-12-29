import Conjectures.Goldbach.LocalLegendreRunShiftGridTaylor
import Conjectures.Goldbach.LocalLegendreRunShiftGridShape

/-! Center the real part and the residual frequency together, using the upper endpoint of the block. -/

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

open Complex (I)

def phase (t : ℝ) (n : ℕ) : ℂ := (n:ℂ)^(-((t:ℂ)*I))
def shift (z : ℂ) (t : ℝ) := z - (t:ℂ)*I
def column (P : ℕ) (a : ℕ → ℂ) (t : ℝ) (k : ℕ) :=
  powerSum (Icc 1 P) (fun n => a n*phase t n) (fun n => (radius P n:ℂ)) k

theorem shift_le {z : ℂ} {t : ℝ} (u : |z.re| ≤ 1) (v : |z.im-t| ≤ 1) :
    ‖shift z t‖ ≤ 2 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp [shift]
  linarith

theorem center (P : ℕ) (a : ℕ → ℂ) (z : ℂ) (t : ℝ) :
    (∑ n ∈ Icc 1 P, a n*phase t n * Complex.exp ((radius P n:ℂ)*shift z t)) =
      Complex.exp ((log P:ℂ)*shift z t) * dirichletPoly a P z := by
  unfold dirichletPoly phase radius shift
  rw [mul_sum]
  apply sum_congr rfl
  intro n i
  have p : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp i).1)
  rw [Complex.cpow_def_of_ne_zero p, Complex.cpow_def_of_ne_zero p,Complex.ofReal_sub,
    Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast, mul_assoc,←Complex.exp_add,
    mul_left_comm (Complex.exp _),←Complex.exp_add]
  congr 2
  ring

theorem witness {P : ℕ} (p : 1 ≤ P) (a : ℕ → ℂ) {z : ℂ} {t : ℝ}
    (u : |z.re| ≤ 1) (v : |z.im-t| ≤ 1) :
    ∃ k, 2*((P:ℝ)^z.re * ‖dirichletPoly a P z‖/18) ≤ ‖column P a t k‖ := by
  apply find_degree _ _ _ (shift_le u v)
  rw [center P a z t,norm_mul,Complex.norm_exp, Real.rpow_def_of_pos (by exact_mod_cast p : (0:ℝ) < P)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, shift, Complex.sub_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, le_refl]

#print axioms shift_le
#print axioms center
#print axioms witness
end LocalLegendre.RunShiftGrid
