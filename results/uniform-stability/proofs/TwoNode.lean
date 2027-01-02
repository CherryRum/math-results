import Parameter

open Real
open scoped FourierTransform
namespace ConjectureLab.Brocard.Spill
noncomputable section

/-- The two modes in the modulated periodisation at a node x. -/
def pulse (p q : ℂ) (t x : ℝ) : ℂ := phase x (-t) * p + phase x (1-t) * q

private lemma sideExp (x : ℝ) :
    side x = Complex.exp (↑(-(2*π*x)) * Complex.I) := by
  unfold side
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma pulseFactor (p q : ℂ) (t x : ℝ) :
    pulse p q t x = phase x (-t) * (p + q * side x) := by
  have h : phase x (1-t) = phase x (-t) * side x := by
    rw [sideExp]
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold pulse
  rw [h]
  ring

/-- Quantitative inversion of the sampled two-mode system at opposite nodes. -/
lemma nodeSolve {d t : ℝ} (hd : 0 < d) (hu : d < 1/2) (p q : ℂ) :
    2 * sin (2*π*d) * max ‖p‖ ‖q‖ ≤ ‖pulse p q t d‖ + ‖pulse p q t (-d)‖ := by
  have hs : 0 < sin (2*π*d) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have he (x : ℝ) : ‖side x‖ = 1 := by
    rw [sideExp, Complex.norm_exp_ofReal_mul_I]
  have hn (x : ℝ) : ‖pulse p q t x‖ = ‖p + q * side x‖ := by
    rw [pulseFactor, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul]
  have det : 2 * sin (2*π*d) ≤ ‖side (-d) - side d‖ := by
    apply le_trans _ (Complex.im_le_norm _)
    rw [Complex.sub_im, sideExp, sideExp, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im, mul_neg, neg_neg, sin_neg]
    linarith
  rw [hn, hn, mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · apply le_trans (mul_le_mul_of_nonneg_right det (norm_nonneg p))
    rw [← norm_mul, show (side (-d) - side d) * p =
      (p + q * side d) * side (-d) - (p + q * side (-d)) * side d by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul (p + q * side (-d)), he, he, mul_one, mul_one]
  · apply le_trans (mul_le_mul_of_nonneg_right det (norm_nonneg q))
    rw [← norm_mul, show (side (-d) - side d) * q =
      (p + q * side (-d)) - (p + q * side d) by ring]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)

/-- The extremal window has the same two-mode value at both nodes. -/
lemma pulse_window {d t x : ℝ} (hd : 0 < d) (hu : d < 1/2)
    (lt : 0 ≤ t) (ut : t ≤ 1) (hx : x = d ∨ x = -d) :
    pulse (𝓕 (window d) t) (𝓕 (window d) (t-1)) t x = ↑(sin (2*π*d)) := by
  obtain ⟨mw,sw,zw,ew⟩ := sharp hd hu
  have h2 : (1:ℝ) < 2 := by norm_num
  have pw : Sparse d (window d) := by
    apply forcedSamples hd hu (cont d) (window_int hd hu) _ h2 (decay hd hu) zw
      (mw.symm ▸ sw)
    · rw [ew,mw,mul_div_cancel_right₀ _ sw.ne']
    · intro y
      rw [window_real,Complex.ofReal_im]
  have samp := shiftedSum (cont d) h2 (decay hd hu) zw (pw x hx) (t := 0)
    le_rfl zero_le_one
  rw [zw (0-1) (by norm_num), zero_mul, add_zero] at samp
  simp [phase] at samp
  have hphase : phase x (-t) * phase x t = 1 := by
    unfold phase
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  rw [pulseFactor, shiftedSum (cont d) h2 (decay hd hu) zw (pw x hx) lt ut,
    ← mul_assoc, hphase, one_mul, ← samp, transform hd hu]
  simp [arc]

#print axioms nodeSolve
#print axioms pulse_window
end
end ConjectureLab.Brocard.Spill
