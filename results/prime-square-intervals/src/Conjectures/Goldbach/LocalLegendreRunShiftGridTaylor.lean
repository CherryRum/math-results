import Conjectures.Goldbach.LocalLegendreRunQuarterPower

/-! A large exponential mixture on a complex disk forces one large power moment. No truncation. -/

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

variable {ι : Type*}

def powerSum (I : Finset ι) (a x : ι → ℂ) (j : ℕ) := ∑ n ∈ I, a n * (x n)^j

theorem exponential (I : Finset ι) (a x : ι → ℂ) (z : ℂ) :
    HasSum (fun j : ℕ => powerSum I a x j * (z^j / (j.factorial:ℂ)))
      (∑ n ∈ I, a n * Complex.exp (x n*z)) := by
  simp only [powerSum, sum_mul]
  apply hasSum_sum
  intro n _
  rw [Complex.exp_eq_exp_ℂ]
  simpa only [mul_pow,mul_div_assoc,mul_assoc] using
    (NormedSpace.expSeries_div_hasSum_exp (x n*z)).mul_left (a n)

theorem find_degree (I : Finset ι) (a x : ι → ℂ) {z : ℂ} {V : ℝ} (hz : ‖z‖ ≤ 2)
    (h : V ≤ ‖∑ n ∈ I, a n * Complex.exp (x n*z)‖) :
    ∃ j, 2*(V/18) ≤ ‖powerSum I a x j‖ := by
  by_cases hv : V ≤ 0
  · exact ⟨0,le_trans (by linarith : 2*(V/18) ≤ 0) (norm_nonneg _)⟩
  by_contra! b
  have aux : HasSum (fun j : ℕ => 2*(V/18) * ((2:ℝ)^j / j.factorial)) (2*(V/18)*exp 2) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (2:ℝ)).mul_left _
  have t := (exponential I a x z).norm_le_of_bounded aux (by
    intro j
    rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    exact mul_le_mul (b j).le (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)) (by positivity) (by linarith))
  have e : exp 2 < 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,exp_pos 1]
  nlinarith

#print axioms exponential
#print axioms find_degree
end LocalLegendre.RunShiftGrid
