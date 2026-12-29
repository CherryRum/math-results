import Conjectures.Goldbach.LocalLegendreAmplifyBand
import Conjectures.Goldbach.LocalLegendreHybridDensity

/-! Pass to arbitrary heights, both signs and analytic multiplicities as in HybridDensity. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.Amplify
set_option maxHeartbeats 1300000

open LocalLegendre.Spectral
open AnalyticNumberTheory.DirichletLFunctions


theorem all_bands {e : ℝ} (he : valid e) :
    ∃ m : ℕ, ∃ D>(0:ℝ), ∀ {T : ℕ}, 1≤T → ∀ {σ : ℝ}, σ∈Set.Icc (1/2:ℝ) 1 → ∀ S : Finset ℂ,
      (∀ z∈S, riemannZeta z=0 ∧ σ≤z.re ∧ z.re<1 ∧ (T:ℝ)≤z.im ∧ z.im≤2*T) →
      (S.card:ℝ) ≤ D*(1+Real.log T)^(m+21)*(T:ℝ)^(rate e (1-σ)) := by
  obtain ⟨A,hA,ha⟩ := huxley_zeroDensity_band
  obtain ⟨m,B,hB,hb⟩ := large_band he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let F := (zeroDensityN 0 (2*(N:ℝ)):ℝ)
  let D := max A (max B F)
  have hAD : A≤D := le_max_left ..
  have hBD : B≤D := (le_max_left ..).trans (le_max_right ..)
  have hFD : F≤D := (le_max_right ..).trans (le_max_right ..)
  refine ⟨m,D,hA.trans_le hAD,?_⟩
  intro T hT σ hσ S hS
  have hTr : (1:ℝ)≤T := by exact_mod_cast hT
  have hL : 1≤1+Real.log T := by linarith [Real.log_nonneg hTr]
  have hP : 0 ≤ rate e (1-σ) := rate_pos (sub_nonneg.mpr hσ.2)
  have hZ : 1≤(T:ℝ)^(rate e (1-σ)) := Real.one_le_rpow hTr hP
  by_cases hlarge : N≤T
  · by_cases hs : 79/100≤σ
    · apply (hN T hlarge ⟨hs,hσ.2⟩ S hS).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul hBD (pow_le_pow_right₀ hL (by omega))
        (by positivity) (by positivity)) (by positivity)
    · have hh := ha hT hσ S hS
      have u : huxleyExponent σ ≤ rate e (1-σ) := classical_rate he (by linarith)
      exact hh.trans (mul_le_mul (mul_le_mul hAD (pow_le_pow_right₀ hL (by omega))
        (by positivity) (by positivity))
        (Real.rpow_le_rpow_of_exponent_le hTr u) (by positivity) (by positivity))
  · have hsub : S⊆zeroDensityFinset 0 (2*(N:ℝ)) := by
      intro z hz
      obtain ⟨hz₀,hz₁,hz₂,hz₃,hz₄⟩ := hS z hz
      have hTN : (T:ℝ)≤N := by exact_mod_cast (show T≤N by omega)
      exact mem_zeroDensityFinset.mpr ⟨hz₀,by linarith [hσ.1],hz₂,by linarith,by linarith⟩
    have hf : (S.card:ℝ) ≤ F := by dsimp [F]; rw [zeroDensityN_eq_card]; exact_mod_cast card_le_card hsub
    exact hf.trans (hFD.trans ((le_mul_of_one_le_right (hA.le.trans hAD) (one_le_pow₀ hL)).trans
      (le_mul_of_one_le_right (by positivity) hZ)))

theorem density {e : ℝ} (he : valid e) :
    ∃ m : ℕ, ∃ D>(0:ℝ), ∀ σ∈Set.Icc (1/2:ℝ) 1, ∀ T : ℝ, 2≤T →
      (∑ z∈zeroDensityFinset σ T,(zeroMultiplicity z:ℝ))≤D*T^(rate e (1-σ))*(Real.log T)^(m+23) := by
  obtain ⟨m,C,hC,H⟩ := all_bands he
  refine ⟨m,?_⟩
  exact zeroDensity_with_multiplicity_of_power_bound (fun σ => rate e (1-σ)) (m+22)
    (zeroDensity_of_dyadic_power_bound (fun σ => rate e (1-σ)) (m+21)
      (fun _ h => rate_pos (sub_nonneg.mpr h.2)) hC H)

theorem two_sided {e : ℝ} (he : valid e) :
    ∃ m : ℕ, ∃ C : ℝ, 0<C ∧ ∀ {T d : ℝ}, 2 ≤ T → 0 ≤ d → d ≤ 1/2 →
      census (nontrivialZerosUpTo T) d ≤
        C*(1+log T)^(m+23)*T^(rate e d) := by
  obtain ⟨m,C,hC,H⟩ := density he
  refine ⟨m,2*C,by positivity,?_⟩
  intro T d hT hd hu
  let σ := 1-d
  let S := zeroDensityFinset σ T
  have hσ : σ ∈ Set.Icc (1/2:ℝ) 1 := by unfold σ; constructor <;> linarith
  have sp : 0<σ := by linarith [hσ.1]
  have sub : (nontrivialZerosUpTo T).filter (fun z => 1-z.re ≤ d) ⊆ S ∪ S.image star := by
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    have β : σ ≤ z.re := by dsimp [σ]; linarith
    have sym := mem_zeroDensityFinsetSymmetric.mpr (mem_nontrivialZerosUpTo.mp hz)
    rcases mem_union.mp sym with h|h
    · obtain ⟨a,_,b,c,f⟩ := mem_zeroDensityFinset.mp h
      exact mem_union_left _ (mem_zeroDensityFinset.mpr ⟨a,β,b,c,f⟩)
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      obtain ⟨a,_,b,c,f⟩ := mem_zeroDensityFinset.mp hw
      exact mem_union_right _ (mem_image.mpr ⟨w,mem_zeroDensityFinset.mpr
        ⟨a,by simpa using β,b,c,f⟩,rfl⟩)
  have dis : Disjoint S (S.image star) := by
    apply disjoint_left.mpr
    intro z hz he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    have hp := (mem_zeroDensityFinset.mp hz).2.2.2.1
    have hq := (mem_zeroDensityFinset.mp hw).2.2.2.1
    change 0 < -w.im at hp
    linarith
  have eq : (∑ z ∈ S,(zeroMultiplicity (star z):ℝ)) =
      ∑ z ∈ S,(zeroMultiplicity z:ℝ) := by
    apply sum_congr rfl
    intro z hz
    obtain ⟨_,h,h',_⟩ := mem_zeroDensityFinset.mp hz
    exact congrArg Nat.cast (analyticOrderNatAt_riemannZeta_star (sp.trans_le h) h')
  unfold census
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)).trans
  rw [sum_union dis,sum_image (fun _ _ _ _ h => star_injective h),eq,←two_mul]
  have hh := H σ hσ T hT
  have hl : 0 ≤ log T := Real.log_nonneg (by linarith)
  rw [mul_right_comm C] at hh
  apply (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl (by linarith : log T≤1+log T) (m+23)) hC.le) (by positivity)))
    (by norm_num : (0:ℝ)≤2)).trans_eq
  unfold σ
  rw [sub_sub_cancel]
  ring

#print axioms density
#print axioms two_sided
end LocalLegendre.Amplify
