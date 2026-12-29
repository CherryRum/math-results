import Conjectures.Goldbach.LocalLegendreRunQuarterChoice
import Conjectures.Goldbach.LocalLegendreRunQuarterPower

/-! Monotonicity converts the affine tests into a bound on the two sampling costs. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunQuarter
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

open RunTwoScale (rateAt cost cost_nonneg)

theorem tariff_bound {N W w : ℝ} (n : 1 ≤ N) (s : W ≤ N^w) (p d : ℝ) :
    cost W (N^p) (1-d) ≤ N^(tariff w p d) := by
  have np := zero_lt_one.trans_le n
  unfold cost tariff
  rw [sub_sub_cancel]
  apply max_le
  · rw [←Real.rpow_mul np.le,mul_comm p]
    exact Real.rpow_le_rpow_of_exponent_le n (le_max_left ..)
  apply (mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ (N^p)^(rateAt (1-d)))).trans
  rw [← Real.rpow_mul np.le,← Real.rpow_add np,mul_comm p]
  exact Real.rpow_le_rpow_of_exponent_le n (le_max_right ..)

theorem mixed_cost {N T p q σ : ℝ} (h : Scales N T) (s : σ ∈ Set.Icc (59/100:ℝ) (84/100))
    (f : fits p q (1-σ)) :
    cost (width N) (N^p) σ * cost T (N^q) σ ≤ N^(399/100*(1-σ)) := by
  have n := h.base
  have np := zero_lt_one.trans_le n
  have b : (T:ℝ) ≤ N^(100001/100000:ℝ) := by
    convert h.hi using 2
    unfold e
    norm_num
  have l := tariff_bound n (le_refl (N^(741/1000:ℝ))) p (1-σ)
  have r := tariff_bound n b q (1-σ)
  rw [sub_sub_cancel] at l r
  apply (mul_le_mul l r (cost_nonneg (by positivity) _) (by positivity)).trans
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le n
    (ledger f (by linarith [s.2]) (by linarith [s.1]))

#print axioms tariff_bound
#print axioms mixed_cost
end LocalLegendre.RunQuarter
