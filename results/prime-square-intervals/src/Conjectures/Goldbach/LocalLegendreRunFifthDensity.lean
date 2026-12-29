import Conjectures.Goldbach.LocalLegendreRunFifthGeometry

/-! An explicit bridge at a single real part. The density estimate is an explicit argument in all results using it. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

open Pairs (height)
open Asymptotics

/-- The input is restricted to the line 0.7435 and the region to its right. -/
def DensityAt (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, total H ≤ C*H^(b+ε)

def gmRate : ℝ := 15*(1-7435/10000)/(3+5*(7435/10000))
def easierRate : ℝ := 30/13*(1-7435/10000)

theorem published_rate : gmRate < easierRate := by
  norm_num [gmRate,easierRate]

theorem fixed_line {b : ℝ} (r : b ≤ easierRate) (density : DensityAt b) :
    ∀ᶠ N : ℝ in atTop, total (height N) ≤ N^(5925/10000:ℝ) := by
  obtain ⟨C,_,h⟩ := density (1/10000) (by norm_num)
  have t : Tendsto height atTop atTop :=
    tendsto_rpow_atTop (show (0:ℝ) < 1+1/100000 by norm_num)
  filter_upwards [t.eventually h,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10000)).eventually_ge_atTop C] with N x n c
  have np := zero_lt_one.trans_le n
  apply (x.trans (mul_le_mul_of_nonneg_right c (by unfold height; positivity))).trans
  unfold height
  rw [←Real.rpow_mul np.le,←Real.rpow_add np]
  apply Real.rpow_le_rpow_of_exponent_le n
  unfold easierRate at r
  linarith

theorem thin_of_count {N : ℝ} (b : total (height N) ≤ N^(5925/10000:ℝ)) :
    Thin N := fun h => (not_le.mpr (total_large h)) b

theorem eventually_thin {b : ℝ} (r : b ≤ easierRate) (density : DensityAt b) :
    ∀ᶠ N : ℕ in atTop, Thin N := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (fixed_line r density)]
    with N h using thin_of_count h

#print axioms published_rate
#print axioms fixed_line
#print axioms thin_of_count
#print axioms eventually_thin
end LocalLegendre.RunFifth
