import Conjectures.Goldbach.LocalLegendreSpectralKernel
import Conjectures.Goldbach.LocalLegendreAmplifyMass

/-! A dilated Gaussian Gram estimate for waves with complex exponents. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Spectral
namespace LocalLegendre.Locality
set_option maxHeartbeats 1300000


open private A full_bound from Conjectures.Goldbach.LocalLegendreSpectralKernel

def kernel (W : ℝ) (z w : ℂ) : ℝ := (1+((z.im-w.im)/W)^2)⁻¹

theorem gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : ℝ}, 1 ≤ W →
      ∀ (S : Finset ℂ) (c : ℂ → ℂ), (∀ z ∈ S, 0 < z.re ∧ z.re < 1) →
      W*(∫ t in (0:ℝ)..(3/W), ‖wave S c t‖^2) ≤
        C*(∑ z ∈ S, ∑ w ∈ S, ‖c z‖*‖c w‖*kernel W z w) := by
  have hA : 0 ≤ A := norm_nonneg _
  refine ⟨Real.exp 9*(A*Real.exp 1*4+1),by positivity,?_⟩
  intro W hw S c hs
  have wp : 0<W := by linarith
  have w0 : (W:ℂ) ≠ 0 := by exact_mod_cast wp.ne'
  let Z (z : ℂ) := z/(W:ℂ)
  let d (z : ℂ) := c (z*W)
  have zi : Set.InjOn Z S := fun _ _ _ _ h => div_left_inj₀ w0 |>.mp h
  have eq (z : ℂ) : d (Z z) = c z := by unfold d Z; rw [div_mul_cancel₀ _ w0]
  have sub (z : ℂ) (hz : z ∈ S.image Z) : 0 < z.re ∧ z.re < 1 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨p,q⟩ := hs y hy
    unfold Z
    rw [Complex.div_ofReal_re]
    exact ⟨by positivity,(div_lt_iff₀ wp).mpr (by linarith)⟩
  have wave_eq (t : ℝ) : wave (S.image Z) d t = wave S c (t/W) := by
    unfold wave
    rw [sum_image zi]
    apply sum_congr rfl
    intro z _
    rw [eq,Complex.ofReal_div]
    unfold Z
    ring_nf
  have key (z w : ℂ) :
      (1+((Z z).im-(Z w).im)^2)⁻¹ = kernel W z w := by
    unfold Z kernel
    rw [Complex.div_ofReal_im,Complex.div_ofReal_im,sub_div]
  obtain ⟨hi,hg⟩ := full_bound (S.image Z) d sub
  simp_rw [sum_image zi,eq,key] at hg
  let F (t : ℝ) := ‖wave (S.image Z) d t‖^2
  let G (t : ℝ) := Real.exp (-t^2)*F t
  have hc : Continuous F := (wave_cont _ _).norm.pow 2
  change Integrable G at hi
  have hu : (∫ t in (0:ℝ)..3, F t) ≤ Real.exp 9*∫ t, G t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤3),←integral_const_mul]
    apply (setIntegral_mono_on (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((hi.const_mul _).integrableOn) measurableSet_Ioc ?_).trans
    · exact setIntegral_le_integral (hi.const_mul _) (ae_of_all _ fun t => by
        dsimp [G,F]; positivity)
    · intro t ht
      change F t ≤ Real.exp 9*(Real.exp (-t^2)*F t)
      rw [←mul_assoc,←Real.exp_add]
      exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr (by
        nlinarith [ht.1,ht.2]))
  have idt : (∫ t in (0:ℝ)..3, F t) = W*(∫ t in (0:ℝ)..(3/W), ‖wave S c t‖^2) := by
    unfold F
    simp_rw [wave_eq]
    simpa only [zero_div,smul_eq_mul] using intervalIntegral.integral_comp_div
      (a:=(0:ℝ)) (b:=3) (fun x => ‖wave S c x‖^2) wp.ne'
  rw [←idt,mul_assoc (Real.exp 9)]
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply hg.trans
  exact mul_le_mul_of_nonneg_right (by linarith)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold kernel; positivity)

#print axioms gaussian
end LocalLegendre.Locality
