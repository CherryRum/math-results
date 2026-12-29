import Conjectures.Goldbach.LocalLegendreRunCurveBoxFinite
import Conjectures.Goldbach.LocalLegendreRunCurveBoxVelocity

/-! Eliminate the exceptional correlations and close the critical dyadic count unconditionally. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.RunCurveBox
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

open RunShiftGrid (Regime edge variation depth test span peak corr)
open RunTandem (Room slack)
open RunQuarter (smallX)
variable {N a d u v : ℝ} {T i l r h : ℕ}

theorem no_excess (n : Room N) (g : Regime N T i a) (w : v ∈ Set.Icc (T:ℝ) (2*T))
    (p : 1 ≤ l) (m : 2^i ≤ l*smallX T) (t : r ≤ edge i) (b : 1 ≤ h) (k : h ≤ depth N a) :
    corr l r h v ≤ test N a v h := by
  have np := zero_lt_one.trans_le n.base
  by_cases j : l ≤ r
  · have f := priced n g w p m j t b k
    apply ((correlation f.frame).trans f.sum_cost).trans_eq
    have e : (Real.sqrt (edge i:ℝ)) = N^(a/2) := by
      rw [g.power,Real.sqrt_eq_rpow,←Real.rpow_mul np.le,div_eq_mul_one_div a]
    have q : (ratio N)⁻¹ = N^(-122/1000:ℝ) := by rw [ratio,neg_div,Real.rpow_neg np.le]
    have x : ratio N*(Real.sqrt (edge i:ℝ))⁻¹ = N^(122/1000-a/2) := by
      rw [ratio,e,Real.rpow_sub np,←div_eq_mul_inv]
    have y : slack N^20 = N^(2/1000:ℝ) := by rw [slack_pow n];norm_num
    rw [test,square_edge g,y,q,x]
  have y : 0 < v := lt_of_lt_of_le (by positivity) (RunShiftGrid.height g w).1
  simp only [corr,RunShiftGrid.shell,RunShiftGrid.allPairs,RunShiftGrid.factors,
    Icc_eq_empty_of_lt (lt_of_not_ge j),empty_product,filter_empty,sum_empty]
  unfold test variation
  positivity

theorem critical_count :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d u : ℝ} {S Z : Finset ℂ},
    Regime N T i a → d ∈ Set.Icc (16/100:ℝ) (41/100) →
    (∀ z ∈ Z, riemannZeta z=0 ∧ 1-d ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ z ∈ Z, peak T i z) →
    S ⊆ Z → (∀ z ∈ S, u ≤ z.im ∧ z.im ≤ u+span N) →
    (S.card:ℝ)*Z.card ≤ N^(399/100*d+Locality.e) := by
  filter_upwards [RunShiftGrid.critical,RunTandem.room] with N z n T i a d u S Z g e y f sub w
  by_contra! j
  obtain ⟨v,k,l,r,p,m,t,b,J,c,o⟩ := z g e y f sub w j
  have jpos : 0 < (J.card:ℝ) := lt_of_lt_of_le zero_lt_one (b.trans c.le)
  obtain ⟨h,x⟩ := card_pos.mp (show 0 < J.card by exact_mod_cast jpos)
  obtain ⟨d₁,d₂,ex⟩ := o h x
  exact ex.not_ge (no_excess n g k p m t (by exact_mod_cast b.trans d₁) d₂.le)

#print axioms no_excess
#print axioms critical_count
end LocalLegendre.RunCurveBox
