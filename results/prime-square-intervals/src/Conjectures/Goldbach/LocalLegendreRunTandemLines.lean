import Conjectures.Goldbach.LocalLegendreRunTandemFamily

/-! All differentiated polynomials have the same support and a uniform coefficient envelope. -/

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
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}

open Complex (I)


def loaded (A : ℕ → ℂ) (k : ℕ) (u : ℝ) (n : ℕ) :=
  logs A k n * (((n:ℝ)^(-u):ℝ):ℂ)

theorem level_eq (h : Block S P D) (s : ∀ n ∈ Icc 1 P, n ∉ S → A n = 0)
    (k : ℕ) (u : ℝ) :
    level A P k u = fun t => ‖tone S (loaded A k u) t‖^2 := by
  funext t
  unfold level tone dirichletPoly
  have e (n : ℕ) (i : n ∈ Icc 1 P) (j : n ∉ S) :
      logs A k n * (n:ℂ)^(-((u:ℂ)+(t:ℂ)*I)) = 0 := by simp [logs,s n i j]
  rw [← sum_subset h.sub e]
  congr 2
  apply sum_congr rfl
  intro n i
  have np : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp (h.sub i)).1
  have nc : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (mem_Icc.mp (h.sub i)).1
  rw [loaded,mul_assoc,osc,Real.rpow_def_of_pos np,Complex.ofReal_exp,←Complex.exp_add,
    Complex.cpow_def_of_ne_zero nc,← Complex.ofReal_natCast,← Complex.ofReal_log np.le]
  congr 2
  push_cast
  ring

theorem loaded_le (h : Block S P D) (s : ∀ n ∈ S, ‖A n‖*(n:ℝ)^(-σ) ≤ C)
    (hu : σ ≤ u) (hk : k ≤ 2) (i : n ∈ S) :
    ‖loaded A k u n‖ ≤ C*(1+log P)^2 := by
  obtain ⟨a,b⟩ := mem_Icc.mp (h.sub i)
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast a
  have np := zero_lt_one.trans_le nn
  have ln := log_nonneg nn
  have l := Real.log_le_log np (by exact_mod_cast b : (n:ℝ) ≤ P)
  have v : ‖Complex.log n‖ = log n := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_log np.le,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ln]
  rw [loaded,logs,norm_mul,norm_mul,norm_pow,norm_neg,v,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (n:ℝ)^(-u)),mul_right_comm]
  have e := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nn (neg_le_neg hu))
    (norm_nonneg (A n))).trans (s n i)
  exact mul_le_mul e ((pow_le_pow_left₀ ln (by linarith : log n ≤ 1+log P) k).trans
    (pow_le_pow_right₀ (by linarith) hk)) (by positivity) ((by positivity : 0 ≤ ‖A n‖*(n:ℝ)^(-u)).trans e)

#print axioms level_eq
#print axioms loaded_le
end LocalLegendre.RunTandem
