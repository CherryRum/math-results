import Batteries.Tactic.OpenPrivate
import Conjectures.Goldbach.LocalLegendreHybridScale
import Conjectures.Goldbach.LocalLegendreHybridSecond

/-! Modify the dyadic proof of HuxleyDensity.lean: use a cutoff Y<T
in the rightmost strip and apply the pointwise second alternative. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.DirichletLFunctions
namespace LocalLegendre.Hybrid
set_option maxHeartbeats 1200000

open Complex (I)
open private unit_interval_zero_count from AnalyticNumberTheory.PrimeDistribution.HuxleyDensity

theorem large_band :
    ∃ D>(0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ {σ : ℝ}, σ∈Set.Icc (5/6:ℝ) 1 → ∀ S : Finset ℂ,
      (∀ z∈S, riemannZeta z=0 ∧ σ≤z.re ∧ z.re<1 ∧ (T:ℝ)≤z.im ∧ z.im≤2*T) →
      (S.card:ℝ) ≤ D*(1+Real.log T)^21*(T:ℝ)^(target σ) := by
  obtain ⟨A,hA,hdetect⟩ := huxley_zero_detector
  obtain ⟨K,hK,hunit⟩ := unit_interval_zero_count
  obtain ⟨M,hM,hmob⟩ := huxley_mobius_weak_distribution
  obtain ⟨C₁,hC₁,hI⟩ := huxley_typeI_count hK
  obtain ⟨C₂,hC₂,hII⟩ := second_count hK hM hA
  refine ⟨5*C₁+2*C₂,by positivity,?_⟩
  have hlog : ∀ᶠ T : ℕ in atTop, 4≤Real.log T :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have gt := (tendsto_rpow_atTop (by unfold lengthPower; norm_num : 0<lengthPower)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hdetect,hlog,eventually_ge_atTop 16,gt.eventually_ge_atTop 16]
    with T hd hlog hT hxc σ hσ S hS
  change 16 ≤ (T:ℝ)^lengthPower at hxc
  have hs : σ ∈ Set.Icc (3/4:ℝ) 1 := ⟨by linarith [hσ.1],hσ.2⟩
  have hTr : (16:ℝ)≤T := by exact_mod_cast hT
  have hT0 : 0<(T:ℝ) := by linarith
  have hT₁ : 1≤T := by omega
  let X := ⌊(T:ℝ)^(lengthPower)⌋₊
  let Y := (T:ℝ)^(horizon σ)
  let Z := (T:ℝ)^(target σ)
  let L := 1+Real.log T
  let V := 1/(8*A*L*Y^(1/2-σ))
  have hL : 1≤L := by dsimp [L]; linarith
  have hY0 : 0<Y := Real.rpow_pos_of_pos hT0 _
  have hZ : 0≤Z := Real.rpow_nonneg hT0.le _
  obtain ⟨hX,_,hXP,hPT,hTY,hY⟩ := cut_range (by linarith : 1≤(T:ℝ)) hσ
  have hXT : X≤T := Nat.cast_le.mp (hXP.trans hPT)
  have hXY : (X:ℝ)≤Y := hXP.trans hTY
  have hTY' : (16:ℝ)≤Y := hxc.trans hTY
  have hY₁ : 1≤Y := by linarith
  have hgap : 1/Real.log T ≤ σ-1/2 := (div_le_iff₀ (by linarith)).mpr
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr (hσ.1)) (sub_nonneg.mpr hlog),hlog,hσ.1])
  let large (z : ℂ) := (1/8:ℝ)≤‖∑ n∈Ioc X ⌊Y⌋₊, inghamRieszCoeff X Y n*(n:ℂ)^(-z)‖
  let S₁ := S.filter large
  let S₂ := S.filter (fun z => ¬large z)
  have hS₁ : S₁⊆S := filter_subset ..
  have hS₂ : S₂⊆S := filter_subset ..
  have hbal := balanced (by linarith : 1≤(T:ℝ)) hσ
  change (⌊Y⌋₊:ℝ)^(2*(1-σ))+(T:ℝ)*(X:ℝ)^(4-6*σ) ≤ 5*Z ∧
    (T:ℝ)^(1/3:ℝ)*X*(Y^(1/2-σ))^2+
    (T:ℝ)^2*X*(Y^(1/2-σ))^6 ≤ 2*Z at hbal
  have hc₁ := hI hT₁ hX ((Nat.one_le_floor_iff _).mpr hY₁) ((Nat.floor_le hY0.le).trans hY)
    hs (inghamRieszCoeff X Y) (norm_inghamRieszCoeff hY0 X) S₁
    (fun z hz => ⟨(hS z (hS₁ hz)).2.1,(hS z (hS₁ hz)).2.2.2⟩)
    (hunit hT₁ (by linarith [hσ.1] : 1/2≤σ) S₁ (fun z hz => hS z (hS₁ hz)))
    (fun z hz => (mem_filter.mp hz).2)
  have h₁ : (S₁.card:ℝ) ≤ C₁*L^21*(5*Z) := hc₁.trans (mul_le_mul_of_nonneg_left hbal.1 (by positivity))
  let J (z : ℂ) := ∫ v in -(4*(T:ℝ))..4*T, (1/(1+|v|)^4)*
    (‖riemannZeta ((1/2:ℂ)+((z.im+v:ℝ):ℂ)*I)‖*
      ‖dirichletPoly (fun n => (μ n:ℂ)) X ((1/2:ℂ)+((z.im+v:ℝ):ℂ)*I)‖)
  have hJ (z : ℂ) : 0≤J z := intervalIntegral.integral_nonneg (by linarith : -(4*(T:ℝ))≤4*T) (fun _ _ => by positivity)
  have hd₂ (z : ℂ) (hz : z∈S₂) : V≤J z := by
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hS z (hS₂ hz)
    have he := (hd X Y z hX hXT hXY hTY' hY (by linarith) h₂ h₃ h₄ h₀).resolve_left (mem_filter.mp hz).2
    change 1/8 ≤ A*L*Y^(1/2-z.re)*J z at he
    have hb := Real.rpow_le_rpow_of_exponent_le hY₁ (by linarith : 1/2-z.re≤1/2-σ)
    apply (div_le_iff₀ (by positivity : 0<8*A*L*Y^(1/2-σ))).mpr
    linarith only [he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity : 0≤A*L)) (hJ z))]
  have him (z : ℂ) (hz : z∈S₂) : 0≤z.im ∧ z.im≤2*T :=
    ⟨hT0.le.trans (hS z (hS₂ hz)).2.2.2.1,(hS z (hS₂ hz)).2.2.2.2⟩
  have hf (j : ℕ) (_ : j<2*T+1) : ((S₂.filter (fun z => ⌊z.im⌋₊=j)).card:ℝ) ≤ K*(1+Real.log T) := by
    apply le_trans _ (hunit hT₁ (by linarith [hσ.1] : 1/2≤σ) S₂ (fun z hz => hS z (hS₂ hz)) (j:ℝ))
    apply Nat.cast_le.mpr; apply card_le_card
    intro z hz
    obtain ⟨hs,hj⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hs,by simpa only [←hj] using Nat.floor_le (him z hs).1,
      by simpa only [←hj] using (Nat.lt_floor_add_one z.im).le⟩
  have hc₂ := hII hT₁ hX (by positivity : 0<Y^(1/2-σ)) him hf hd₂ (hmob hX hXT)
  have h₂ := hc₂.trans (mul_le_mul_of_nonneg_left hbal.2 (by positivity : 0≤C₂*L^20))
  have hc : (S.card:ℝ)=S₁.card+(S₂.card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=S) large).symm
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by decide : 20≤21))
    (by positivity : 0≤C₂*Z)
  change (S.card:ℝ)≤(5*C₁+2*C₂)*L^21*Z
  linarith only [hc,h₁,h₂,hh]

#print axioms large_band
end LocalLegendre.Hybrid
