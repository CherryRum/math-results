import Conjectures.Goldbach.LocalLegendreRunQuarterPower

/-! An order preserving weight profile from any finite set of logarithmic powers. -/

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

def radius (P n : ℕ) : ℝ := log P - log n
def profile (P : ℕ) (A : Finset ℕ) (n : ℕ) : ℝ := ∑ j ∈ A, (radius P n)^j

variable {P M n m : ℕ}

theorem radius_range (u : 1 ≤ M) (x : M ≤ n) (y : n ≤ P) (e : P ≤ 2*M) :
    0 ≤ radius P n ∧ radius P n ≤ 3/4 := by
  have t : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have f : (P:ℝ) ≤ 2*n := by exact_mod_cast (show P ≤ 2*n by omega)
  have g := log_le_log (show (0:ℝ) < P by exact_mod_cast (show 0 < P by omega)) f
  rw [Real.log_mul (by norm_num) t.ne'] at g
  unfold radius
  exact ⟨sub_nonneg.mpr (log_le_log t (by exact_mod_cast y)), by linarith [Real.log_two_lt_d9]⟩

theorem profile_range (u : 1 ≤ M) (x : M ≤ n) (y : n ≤ P) (e : P ≤ 2*M)
    (A : Finset ℕ) : 0 ≤ profile P A n ∧ profile P A n ≤ 4 := by
  obtain ⟨l,r⟩ := radius_range u x y e
  unfold profile
  have h := hasSum_geometric_of_lt_one l (show radius P n < 1 by linarith)
  refine ⟨sum_nonneg fun _ _ => pow_nonneg l _,?_⟩
  calc
    _ ≤ ∑' j : ℕ, (radius P n)^j := h.summable.sum_le_tsum A fun j _ => pow_nonneg l j
    _ = _ := h.tsum_eq
    _ ≤ 4 := by rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-radius P n)];linarith

theorem profile_decreases (u : 1 ≤ n) (x : n ≤ m) (y : m ≤ P)
    (A : Finset ℕ) : profile P A m ≤ profile P A n := by
  have t : (0:ℝ) < n := by exact_mod_cast u
  have b : (0:ℝ) < m := t.trans_le (by exact_mod_cast x)
  have g := log_le_log t (show (n:ℝ) ≤ m by exact_mod_cast x)
  have j := log_le_log b (show (m:ℝ) ≤ P by exact_mod_cast y)
  exact sum_le_sum fun k _ => pow_le_pow_left₀ (sub_nonneg.mpr j) (sub_le_sub_left g _) _

#print axioms radius_range
#print axioms profile_range
#print axioms profile_decreases
end LocalLegendre.RunShiftGrid
