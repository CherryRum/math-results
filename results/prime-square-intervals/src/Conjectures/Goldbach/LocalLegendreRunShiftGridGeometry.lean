import Conjectures.Goldbach.LocalLegendreRunShiftGridScale

/-! A uniform integral shift length with a small normalized frequency displacement. -/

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

open RunQuarter (Scales smallX limit)
open Locality (pay)
variable {N a d u H : ℝ} {T i : ℕ}


theorem time_grid (n : 1 ≤ N) :
    ((⌊span N⌋₊+1:ℕ):ℝ) ≤ 2*N^(761/1000:ℝ) := by
  have j : 1 ≤ span N := Real.one_le_rpow n (by norm_num)
  have t := Nat.floor_le (zero_le_one.trans j)
  push_cast
  unfold span at *
  linarith

theorem grid_fits (r : Regime N T i a) :
    0 ≤ drift N ∧ drift N ≤ 1/2 ∧
    ((⌊span N⌋₊+1:ℕ):ℝ)*depth N a * (smallX T:ℝ)^2 ≤ drift N * ((2^i:ℕ):ℝ)^2 := by
  have n := r.scales.base
  have np := zero_lt_one.trans_le n
  have w := r.scales.slack
  have g : 2 ≤ N^(15/100:ℝ) := w.trans (Real.rpow_le_rpow_of_exponent_le n (by norm_num))
  refine ⟨Real.rpow_nonneg np.le _,?_,?_⟩
  · unfold drift
    rw [show (-15/100:ℝ)=-(15/100) by norm_num,Real.rpow_neg np.le,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) g
  have j := (depth_est r).2.1
  have x := (short_x r).2.1
  have f := r.power
  unfold edge at f
  push_cast at f
  have y : ((2^i:ℕ):ℝ) = N^a/2 := by push_cast;linarith
  rw [y,div_pow]
  apply (mul_le_mul (mul_le_mul (time_grid n) j (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) x 2) (by positivity) (by positivity)).trans
  unfold drift
  rw [←mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<2^2)]
  have t : (8:ℝ) ≤ N^(3/10000:ℝ) := by
    have g := pow_le_pow_left₀ (by norm_num) w 3
    rw [←Real.rpow_mul_natCast np.le] at g
    convert g using 1 <;> norm_num
  calc
    _ = 8*N^(761/1000+(2*a-925/1000)+2/10000*2) := by
      rw [Real.rpow_add np,Real.rpow_add np,Real.rpow_mul np.le,Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right t (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_add np,←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
      exact Real.rpow_le_rpow_of_exponent_le n (by push_cast;linarith)

#print axioms time_grid
#print axioms grid_fits
end LocalLegendre.RunShiftGrid
