import Parameter

open Real Set MeasureTheory
open scoped FourierTransform

namespace ConjectureLab.Brocard.Spill
noncomputable section

/-- The unit complex phase is Lipschitz in its first argument. -/
lemma phase_dist (x y t : ℝ) : ‖phase x t - phase y t‖ ≤ 2 * π * |t| * |x-y| := by
  have factor : phase x t - phase y t =
      (Complex.exp (Complex.I * ↑(-2 * π * t * (x-y))) - 1) * phase y t := by
    unfold phase
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [factor, norm_mul, show ‖phase y t‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos pi_pos, abs_neg]
  norm_num

private lemma bandMoment : ∫ t : ℝ in Icc (-1 : ℝ) 1, |t| = 1 := by
  have cc : Continuous (fun t : ℝ => |t|) := continuous_id.abs
  have l : (∫ t : ℝ in (-1 : ℝ)..0, |t|) = ∫ t : ℝ in (-1 : ℝ)..0, -t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact fun _ ht => abs_of_nonpos ht.2
  have r : (∫ t : ℝ in (0 : ℝ)..1, |t|) = ∫ t : ℝ in (0 : ℝ)..1, t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun _ ht => abs_of_nonneg ht.1
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (cc.intervalIntegrable (-1) 0) (cc.intervalIntegrable 0 1), l, r,
    intervalIntegral.integral_neg, integral_id, integral_id]
  norm_num

/-- Bounds in physical space from a uniform bound on the frequency interval. -/
theorem bandControl {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0) {B : ℝ} (hB : 0 ≤ B)
    (bd : ∀ t, ‖𝓕 f t‖ ≤ B) :
    (∀ x, ‖f x‖ ≤ 2*B) ∧ ∀ x y : ℝ, ‖f x - f y‖ ≤ 2*π*B*|x-y| := by
  have co : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have it : Integrable (𝓕 f) := by
    apply co.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    intro t ht
    exact abs_le.mp (le_of_not_gt fun h => ht (hz _ h.le))
  have inv (x : ℝ) : f x = ∫ t : ℝ in Icc (-1 : ℝ) 1, phase (-x) t * 𝓕 f t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro t ht
      rw [hz t (le_of_not_gt fun h => ht (abs_le.mp h.le)), mul_zero])]
    calc
      f x = 𝓕 (𝓕 f) (-x) := by
        rw [← Real.fourierInv_eq_fourier_neg, hc.fourierInv_fourier_eq hi it]
      _ = _ := by
        rw [Real.fourier_real_eq_integral_exp_smul]
        apply integral_congr_ae
        filter_upwards with t
        simp only [smul_eq_mul, phase, mul_right_comm (-2 * π) t (-x)]
  constructor
  · intro x
    rw [inv x]
    calc
      _ ≤ ∫ _ : ℝ in Icc (-1 : ℝ) 1, B := by
        refine norm_integral_le_of_norm_le (continuous_const.integrableOn_Icc) ?_
        filter_upwards with t
        rw [norm_mul, show ‖phase (-x) t‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
        exact bd t
      _ = _ := by rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]; norm_num
  · intro x y
    have cv (a : ℝ) : Continuous fun t : ℝ => phase (-a) t * 𝓕 f t := by
      exact Continuous.mul (by unfold phase; fun_prop) co
    rw [inv x, inv y, ← integral_sub (cv x).integrableOn_Icc (cv y).integrableOn_Icc]
    calc
      _ ≤ ∫ t : ℝ in Icc (-1 : ℝ) 1, 2*π*B*|x-y| * |t| := by
        refine norm_integral_le_of_norm_le
          ((continuous_const.mul continuous_id.abs).integrableOn_Icc) ?_
        filter_upwards with t
        rw [← sub_mul, norm_mul]
        refine (mul_le_mul_of_nonneg_left (bd t) (norm_nonneg _)).trans ?_
        refine (mul_le_mul_of_nonneg_right (phase_dist (-x) (-y) t) hB).trans ?_
        rw [show -x - -y = -(x-y) by ring, abs_neg]
        exact le_of_eq (by ring)
      _ = _ := by rw [integral_const_mul, bandMoment, mul_one]

#print axioms phase_dist
#print axioms bandControl

end
end ConjectureLab.Brocard.Spill
