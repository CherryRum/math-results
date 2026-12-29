import Conjectures.Goldbach.LocalLegendreHybridScale

/-! Power selection for a short Riesz detector. The gap parameter can
approach zero. It is fixed before the height tends to infinity. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.Amplify
set_option maxHeartbeats 1300000

def valid (e : ℝ) := 0 < e ∧ e ≤ 1/1000
def edge (e : ℝ) := 1/6-e
def short (e : ℝ) := e/20
def lower (e : ℝ) := 2/3-4*e/3
def lengthExp (e d : ℝ) := 1/2-e+2*max 0 (d-edge e)
def rate (e d : ℝ) := if d ≤ edge e then (2-e)*d else 4*d-1/3+2*e

theorem rate_pos {d e : ℝ} (l : 0≤d) : 0 ≤ rate e d := by
  unfold rate edge
  split <;> nlinarith

theorem classical_rate {d e : ℝ} (h : valid e) (l : 21/100 ≤ d) :
    12/5*d ≤ rate e d := by
  unfold rate edge
  split <;> linarith [h.1]

theorem length_range {e d : ℝ} (h : valid e) (hu : d≤21/100) :
    0 < short e ∧ short e ≤ lengthExp e d ∧ lengthExp e d ≤ 1 ∧
      0 < lower e ∧ lower e ≤ 1 ∧ (3/2)*lower e ≤ 2*lengthExp e d := by
  unfold short lengthExp lower edge
  rcases h with ⟨p,u⟩
  rcases le_total 0 (d-(1/6-e)) with a|a
  · rw [max_eq_right a]; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left a]; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem rate_bounds {e d : ℝ} (h : valid e) (hl : 0≤d) (hu : d≤21/100) :
    2*lengthExp e d*(2*d) ≤ rate e d ∧
    1+lower e*(4-6*(1-d)) ≤ rate e d ∧
    1/6+short e+lengthExp e d*(d-1/2) ≤ -e/20 := by
  have p := h.1
  have u := h.2
  have ep := mul_nonneg p.le hl
  have t := mul_nonneg p.le (sub_nonneg.mpr u)
  unfold rate lengthExp edge lower short
  by_cases a : d ≤ 1/6-e
  · rw [ite_eq_left a,max_eq_left (by linarith : d-(1/6-e)≤0)]
    have b := sub_nonneg.mpr a
    refine ⟨by nlinarith,?_,?_⟩
    · nlinarith only [t,p,mul_nonneg b (show 0≤2-7*e by linarith)]
    · nlinarith only [p,t,mul_nonneg b (show 0≤1/2-e by linarith)]
  · rw [ite_eq_right a,max_eq_right (by linarith : 0≤d-(1/6-e))]
    have b := sub_nonneg.mpr (not_le.mp a).le
    refine ⟨?_,?_,?_⟩
    · nlinarith only [ep,mul_nonneg b (show 0≤2-8*d by linarith)]
    · nlinarith only [t,p,mul_nonneg b p.le]
    · nlinarith only [p,t,mul_nonneg b (show 0≤1/2-2*d by linarith)]

#print axioms rate_bounds
end LocalLegendre.Amplify
