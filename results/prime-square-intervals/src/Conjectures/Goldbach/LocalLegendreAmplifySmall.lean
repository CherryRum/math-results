import Conjectures.Goldbach.LocalLegendreAmplifyScale
import Conjectures.Goldbach.LocalLegendreSpectralBudget

/-! A uniform strict inequality eliminates the integral alternative. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.Amplify
set_option maxHeartbeats 1300000

theorem small {e A B : ℝ} (he : valid e) (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ T : ℕ in atTop, ∀ {σ β : ℝ} {X : ℕ}, σ ∈ Set.Icc (79/100:ℝ) 1 →
    σ ≤ β → (X:ℝ) ≤ (T:ℝ)^(short e) →
    let L := 1+Real.log T
    let Y := (T:ℝ)^(lengthExp e (1-σ))
    A*L*Y^(1/2-β)*(π*(B*(T:ℝ)^(1/6:ℝ)*L*X)) < 1/8 := by
  have w := Spectral.swallow 2 (by positivity : 0 < 64*π*A*B)
    (by linarith [he.1] : 0 < e/20)
  have hlog : ∀ᶠ T : ℕ in atTop, 1 ≤ Real.log T :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually w,hlog,eventually_ge_atTop 1]
    with T h ht hT σ β X hs hz hx
  intro L Y
  have l : 1 ≤ L := by dsimp [L]; linarith
  have t : (1:ℝ) ≤ T := by exact_mod_cast hT
  have p : 0 < (T:ℝ) := by linarith
  have q : 1-σ ≤ 21/100 := by linarith [hs.1]
  obtain ⟨ps,s,_⟩ := length_range he q
  have y : 1 ≤ Y := Real.one_le_rpow t (ps.le.trans s)
  have m := Real.rpow_le_rpow_of_exponent_le y (by linarith : 1/2-β ≤ 1-σ-1/2)
  have b := (rate_bounds he (sub_nonneg.mpr hs.2) q).2.2
  have g : (T:ℝ)^(1/6:ℝ)*(T:ℝ)^(short e)*Y^(1-σ-1/2) ≤ (T:ℝ)^(-(e/20)) := by
    dsimp only [Y]
    rw [← Real.rpow_mul p.le,← Real.rpow_add p,← Real.rpow_add p]
    exact Real.rpow_le_rpow_of_exponent_le t (by linarith)
  calc
    _ ≤ A*L*Y^(1-σ-1/2)*(π*(B*(T:ℝ)^(1/6:ℝ)*L*(T:ℝ)^(short e))) := by gcongr
    _ = π*A*B*L^2*((T:ℝ)^(1/6:ℝ)*(T:ℝ)^(short e)*Y^(1-σ-1/2)) := by ring
    _ ≤ π*A*B*(2*Real.log T)^2*(T:ℝ)^(-(e/20)) := by
      have hL : L ≤ 2*Real.log T := by dsimp [L]; linarith
      gcongr
    _ < _ := by
      rw [Real.rpow_neg p.le, ← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
      change 64*π*A*B*(Real.log T)^2 ≤ (T:ℝ)^(e/20) at h
      linarith only [h,show 0 < (T:ℝ)^(e/20) by positivity]

#print axioms small
end LocalLegendre.Amplify
