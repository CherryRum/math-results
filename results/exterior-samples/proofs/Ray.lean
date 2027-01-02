import Unique

open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform Topology
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1200000

/-- A direction of zero mass in the minimizing cone above the critical radius. -/
theorem flatMode {x : ℝ} (hx : 1/2 < |x|) : (window (1/2) x).re ≤ 0 := by
  have a : 0 < x^2 - (1/2:ℝ)^2 := by
    rw [← sq_abs x]
    exact sub_pos.mpr (pow_lt_pow_left₀ hx (by norm_num) (by decide))
  rw [exterior (by norm_num : (0:ℝ) < 1/2) hx, Complex.ofReal_re,
    show 2*π*(1/2) = π by ring,cos_pi]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (neg_one_le_cos _))

/-- A full ray with a common positive signed mass and unbounded half-frequency. -/
theorem supercriticalRay {d : ℝ} (hd : 1/2 < d) :
    ∃ (F : ℝ → ℝ → ℂ) (M : ℝ), 0 < M ∧ Function.Injective F ∧
      (∀ a : ℝ, (𝓕 (F a) (1/2)).re = (𝓕 (F 0) (1/2)).re + a) ∧
      ∀ a : ℝ, 0 ≤ a → Continuous (F a) ∧ Integrable (F a) ∧
        (∀ x, (F a x).im = 0) ∧
        (F a =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ)))) ∧
        (∀ t : ℝ, 1 ≤ |t| → 𝓕 (F a) t = 0) ∧
        (𝓕 (F a) 0).re = M ∧
        (∫ x in {x : ℝ | d < |x|}, max (F a x).re 0) / M = 0 := by
  obtain ⟨s,l,r⟩ := exists_between (lt_min hd (by norm_num : (1:ℝ)/2 < 3/4))
  obtain ⟨h,u⟩ := lt_min_iff.mp r
  have hs : 0 < s := by linarith
  have h0 : (0:ℝ)<1/2 := by norm_num
  have h1 : (1:ℝ)/2<3/4 := by norm_num
  have i := window_intWide h0 h1
  have j := window_intWide hs u
  let F := fun a : ℝ => twin d s - (-a) • window (1/2)
  have four (a t : ℝ) : 𝓕 (F a) t =
      (arc (1/2) t - coeff d s • arc s t) - (-a) • arc (1/2) t := by
    unfold F twin
    rw [lincomb (i.sub (j.smul _)) i, lincomb i j, transformWide h0 h1, transformWide hs u]
  have unit : arc (1/2) (1/2) = 1 := by
    unfold arc
    rw [abs_of_pos h0,max_eq_right (by norm_num : (0:ℝ) ≤ 1 - 1/2),
      show 2*π*(1/2)*(1-1/2) = π/2 by ring,sin_pi_div_two,Complex.ofReal_one]
  have slope (a : ℝ) : (𝓕 (F a) (1/2)).re = (𝓕 (F 0) (1/2)).re + a := by
    rw [four,four,unit]
    simp
  have neg : sin (2*π*s) < 0 := by
    have n := sin_neg_of_neg_of_neg_pi_lt
      (show 2*π*s-2*π<0 by nlinarith [pi_pos])
      (show -π<2*π*s-2*π by nlinarith [pi_pos])
    rwa [sin_sub_two_pi] at n
  refine ⟨F,0 - coeff d s * sin (2*π*s),
    sub_pos.mpr (mul_neg_of_pos_of_neg (coeff_pos l h) neg),?_,slope,?_⟩
  · intro a b e
    have aa := slope a
    rw [e,slope b] at aa
    exact (add_left_cancel aa).symm
  intro a ha
  have dec := decayWide h0 h1
  refine ⟨((cont _).sub ((cont _).const_smul _)).sub ((cont _).const_smul _),
    (i.sub (j.smul _)).sub (i.smul _),?_,
    (dec.sub ((decayWide hs u).const_smul_left _)).sub (dec.const_smul_left _),?_,?_,?_⟩
  · intro x
    simp [F,twin,window_real]
  · intro t ht
    rw [four,arc_zero _ _ ht,arc_zero _ _ ht,smul_zero,smul_zero,sub_zero,sub_zero]
  · rw [four]
    simp only [arc,abs_zero,sub_zero,max_eq_right zero_le_one,mul_one,Complex.sub_re,
      Complex.ofReal_re,Complex.smul_re,smul_eq_mul,show 2*π*(1/2)=π by ring,sin_pi,
      mul_zero,sub_zero]
  · suffices (∫ x in {x : ℝ | d < |x|}, max (F a x).re 0) = 0 by rw [this,zero_div]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    apply max_eq_right
    simp only [F,Pi.sub_apply,Pi.smul_apply,Complex.sub_re,Complex.smul_re,smul_eq_mul]
    exact sub_nonpos.mpr ((signTwin l h hx).trans
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha) (flatMode (hd.trans hx))))

#print axioms supercriticalRay
end
end ConjectureLab.Brocard.Spill
