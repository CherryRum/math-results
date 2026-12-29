import Conjectures.Goldbach.LocalLegendreAmplifyCount
import Conjectures.Goldbach.LocalLegendreAmplifyIntegral
import Conjectures.Goldbach.LocalLegendreAmplifySmall
import Conjectures.Goldbach.LocalLegendreHybridBand

/-! A short detector plus integral powers on the strip 79/100 ≤ σ ≤ 1. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.Amplify
set_option maxHeartbeats 1300000

open private unit_interval_zero_count from AnalyticNumberTheory.PrimeDistribution.HuxleyDensity

theorem large_band {e : ℝ} (he : valid e) :
    ∃ m : ℕ, ∃ D > (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ {σ : ℝ}, σ ∈ Set.Icc (79/100:ℝ) 1 → ∀ S : Finset ℂ,
      (∀ z∈S, riemannZeta z=0 ∧ σ≤z.re ∧ z.re<1 ∧ (T:ℝ)≤z.im ∧ z.im≤2*T) →
      (S.card:ℝ) ≤ D*(1+Real.log T)^(m+1)*(T:ℝ)^(rate e (1-σ)) := by
  obtain ⟨A,hA,hdetect⟩ := huxley_zero_detector
  obtain ⟨K,hK,hunit⟩ := unit_interval_zero_count
  obtain ⟨m,D,hD,hI⟩ := amplified_count he hK
  obtain ⟨B,hB,weyl⟩ := Hybrid.short_weyl
  refine ⟨m,D,hD,?_⟩
  have hlog : ∀ᶠ T : ℕ in atTop, 4 ≤ Real.log T :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have pos : 0 < short e := by unfold short; linarith [he.1]
  have gt := (tendsto_rpow_atTop pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hdetect,hlog,eventually_ge_atTop 16,gt.eventually_ge_atTop 16,small he hA hB]
    with T hd hlog hT hxc tiny σ hσ S hS
  change 16 ≤ (T:ℝ)^(short e) at hxc
  have ht : 1 ≤ T := by omega
  have t : (1:ℝ) ≤ T := by exact_mod_cast ht
  have p : 0 < (T:ℝ) := by linarith
  let X := ⌊(T:ℝ)^(short e)⌋₊
  let Y := (T:ℝ)^(lengthExp e (1-σ))
  let L := 1+Real.log T
  have l : 1 ≤ L := by dsimp [L]; linarith
  obtain ⟨_,s,u,_⟩ := length_range he (by linarith [hσ.1] : 1-σ ≤ 21/100)
  have hX : 1 ≤ X := (Nat.one_le_floor_iff _).mpr (by linarith)
  have xp : (X:ℝ) ≤ (T:ℝ)^(short e) := Nat.floor_le (by positivity)
  have hy : (T:ℝ)^(short e) ≤ Y := Real.rpow_le_rpow_of_exponent_le t s
  have y : 16 ≤ Y := hxc.trans hy
  have yt : Y ≤ (T:ℝ) := (Real.rpow_le_rpow_of_exponent_le t u).trans_eq (Real.rpow_one _)
  have y' : Y ≤ (T:ℝ)^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le t (by linarith)
  have gap : 1/Real.log T ≤ σ-1/2 := (div_le_iff₀ (by linarith)).mpr
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr hσ.1) (sub_nonneg.mpr hlog),hlog,hσ.1])
  apply hI ht ((Nat.one_le_floor_iff Y).mpr (by linarith)) hσ (Nat.lt_floor_add_one _)
    (Nat.floor_le (by linarith : 0 ≤ Y)) (inghamRieszCoeff X Y) (norm_inghamRieszCoeff (by linarith) X) S
    (fun z hz => ⟨(hS z hz).2.1,(hS z hz).2.2.2⟩)
    (hunit ht (by linarith [hσ.1] : 1/2 ≤ σ) S hS)
  intro z hz
  obtain ⟨a,b,c,f,g⟩ := hS z hz
  apply (hd X Y z hX (Nat.cast_le.mp (xp.trans (hy.trans yt))) (xp.trans hy) y y'
    (by linarith) c f g a).resolve_right
  have w := integral_bound (X:=X) ht f g (by positivity : 0 < B*(T:ℝ)^(1/6:ℝ)*L) (weyl ht)
  exact not_le.mpr ((mul_le_mul_of_nonneg_left w
    (by positivity : 0 ≤ A*L*Y^(1/2-z.re))).trans_lt (tiny hσ b xp))

#print axioms large_band
end LocalLegendre.Amplify
