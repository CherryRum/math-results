import ConjectureLab.Brocard.SpillSharp
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace ConjectureLab.Brocard.Spill
open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform
noncomputable section
set_option maxHeartbeats 1000000

/- The bounds in SpillSharp are extended to d < 3/4, using 4/(1+x²). -/
theorem boundWide {d : ℝ} (hd : 0 < d) (hu : d < 3/4) {x : ℝ} (hx : 1 ≤ |x|) :
    ‖window d x‖ ≤ 4 * (1 + x^2)⁻¹ := by
  have h₁ : 1 ≤ x^2 := by nlinarith [sq_abs x]
  have h₂ : d^2 < 9/16 := by nlinarith
  have hp : 0 < x^2 - d^2 := by linarith
  have hk : d / (π * (x^2 - d^2)) ≤ 2*(1+x^2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have T := mul_nonneg (sub_nonneg.mpr pi_gt_three.le) hp.le
    have U := mul_pos (show 0 < 3/4-d by linarith) (show 0 < 1+x^2 by positivity)
    nlinarith
  rw [exterior hd (by linarith : d < |x|), Complex.norm_real, norm_eq_abs, abs_mul,
    abs_of_pos (show 0 < d / (π * (x^2 - d^2)) by positivity),show 4 * (1+x^2)⁻¹ = 2 * (1+x^2)⁻¹ * 2 by ring]
  apply mul_le_mul hk _ (abs_nonneg _) (by positivity)
  exact (abs_sub _ _).trans (by linarith [abs_cos_le_one (2*π*d),abs_cos_le_one (2*π*x)])

theorem decayWide {d : ℝ} (hd : 0 < d) (hu : d < 3/4) :
    window d =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  apply IsBigO.of_bound 4
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1:ℝ))] with x hx
  rw [norm_eq_abs] at hx
  apply (boundWide hd hu hx).trans
  rw [Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs, norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (x^2)⁻¹)]
  have h : 0 < x^2 := by nlinarith [sq_abs x]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h (by linarith)) (by norm_num)

theorem window_intWide {d : ℝ} (hd : 0 < d) (hu : d < 3/4) : Integrable (window d) := by
  rw [integrable_iff_integrableAtFilter_cocompact]
  refine ⟨⟨{x : ℝ | 1 ≤ ‖x‖}, tendsto_norm_cocompact_atTop.eventually
    (eventually_ge_atTop 1), ?_⟩, (cont d).locallyIntegrable⟩
  unfold IntegrableOn
  apply (integrable_inv_one_add_sq.const_mul 4).integrableOn.integrable.mono'
  · exact (cont d).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_id.norm)] with x hx
    exact boundWide hd hu (by simpa [Real.norm_eq_abs] using hx)

theorem transformWide {d : ℝ} (hd : 0 < d) (hu : d < 3/4) :
    𝓕 (window d) = arc d := by
  have h := (arc_cont d).fourierInv_fourier_eq (arc_int d) (window_intWide hd hu)
  funext t
  have hh := congrFun h (-t)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg] at hh
  simpa [arc, window] using hh


theorem lincomb {f g : ℝ → ℂ} (i : Integrable f) (j : Integrable g) (a t : ℝ) :
    𝓕 (f - a • g) t = 𝓕 f t - a • (𝓕 g t) := by
  have h := (Real.fourierIntegral_convergent_iff t).mpr i
  have u := (Real.fourierIntegral_convergent_iff t).mpr (j.smul a)
  simp only [Pi.smul_apply] at u
  simp only [Real.fourier_eq, Pi.sub_apply, Pi.smul_apply, smul_sub]
  rw [integral_sub h u, ← integral_smul]
  congr 1
  exact integral_congr_ae (.of_forall fun x => smul_comm _ _ _)

end
end ConjectureLab.Brocard.Spill
