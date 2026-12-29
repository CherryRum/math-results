import Wide
import Critical
namespace ConjectureLab.Brocard.Spill
open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform
noncomputable section
set_option maxHeartbeats 1000000

def coeff (d s : ℝ) := (d^2-s^2)/(2*s*d^2)
def twin (d s : ℝ) := window (1/2) - coeff d s • window s

lemma coeff_pos {d s : ℝ} (l : 1/2 < s) (h : s < d) : 0 < coeff d s := by
  have hs : 0 < s := by linarith
  have hd := hs.trans h
  have e : 0 < d^2-s^2 := by nlinarith
  unfold coeff
  positivity

lemma signTwin {d s x : ℝ} (l : 1/2 < s) (h : s < d) (hx : d < |x|) :
    (twin d s x).re ≤ 0 := by
  have hs : 0 < s := by linarith
  have hd := hs.trans h
  have H : d^2 < x^2 := by rw [← sq_abs x]; exact pow_lt_pow_left₀ hx hd.le (by decide)
  have h₁ : 0 < x^2 - s^2 := by nlinarith
  have h₂ : 0 < x^2 - (1/2:ℝ)^2 := by nlinarith
  have h₃ : 0 < d^2 - s^2 := by nlinarith
  have le : coeff d s * (s / (π * (x^2 - s^2))) ≤ (1/2:ℝ) / (π * (x^2 - (1/2:ℝ)^2)) := by
    unfold coeff
    have pos : 0 < 2^2*x^2-1 := by linarith
    field_simp
    nlinarith [mul_pos (sq_pos_of_pos hs) (sub_pos.mpr H)]
  have lo := Real.neg_one_le_cos (2*π*s)
  have hi := Real.neg_one_le_cos (2*π*x)
  simp only [twin,Pi.sub_apply,Pi.smul_apply, Complex.sub_re,Complex.smul_re,smul_eq_mul,
    exterior (by norm_num : (0:ℝ)<1/2) (l.trans (h.trans hx)),exterior hs (h.trans hx),
    Complex.ofReal_re,show 2*π*(1/2)=π by ring,cos_pi]
  rw [sub_nonpos,← mul_assoc]
  apply le_trans (mul_le_mul_of_nonpos_right le (by linarith : -1 - cos (2*π*x) ≤ 0))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right lo _) (mul_nonneg (coeff_pos l h).le (by positivity))

theorem attains {d : ℝ} (hd : 1/2 < d) : IsLeast (ratios d) 0 := by
  refine ⟨?_,(glbBeyond hd.le).1⟩
  obtain ⟨s,l,r⟩ := exists_between (lt_min hd (by norm_num : (1:ℝ)/2 < 3/4))
  obtain ⟨h,u⟩ := lt_min_iff.mp r
  have hs : 0 < s := by linarith
  have h0 : (0:ℝ)<1/2 := by norm_num
  have h1 : (1:ℝ)/2<3/4 := by norm_num
  have i := window_intWide h0 h1
  have j := window_intWide hs u
  have four (t : ℝ) : 𝓕 (twin d s) t = arc (1/2) t - coeff d s • arc s t := by
    rw [twin,lincomb i j,transformWide h0 h1,transformWide hs u]
  refine ⟨twin d s,(cont _).sub ((cont _).const_smul _),i.sub (j.smul _),?_,
    ⟨2,by norm_num,(decayWide h0 h1).sub ((decayWide hs u).const_smul_left _)⟩,?_,?_,?_⟩
  · intro x
    simp [twin,window_real]
  · intro t ht
    rw [four,arc_zero _ _ ht,arc_zero _ _ ht,smul_zero,sub_zero]
  · have neg : sin (2*π*s) < 0 := by
      have n := sin_neg_of_neg_of_neg_pi_lt
        (show 2*π*s-2*π<0 by nlinarith [pi_pos])
        (show -π<2*π*s-2*π by nlinarith [pi_pos])
      rwa [sin_sub_two_pi] at n
    rw [four]
    simp only [arc,abs_zero,sub_zero,max_eq_right zero_le_one,mul_one,Complex.sub_re,
      Complex.ofReal_re,Complex.smul_re,smul_eq_mul,show 2*π*(1/2)=π by ring,sin_pi]
    exact sub_pos.mpr (mul_neg_of_pos_of_neg (coeff_pos l h) neg)
  · have eq : (∫ x in {x : ℝ | d < |x|}, max (twin d s x).re 0) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      exact fun x hx => max_eq_right (signTwin l h hx)
    rw [eq,zero_div]

theorem full {d : ℝ} (hd : 0 < d) :
    IsGLB (ratios d) (max (1-2*d) 0) ∧ (max (1-2*d) 0 ∈ ratios d ↔ d ≠ 1/2) := by
  rcases lt_trichotomy d (1/2) with h|h|h
  · rw [max_eq_left (by linarith : 0 ≤ 1-2*d)]
    exact ⟨(optimum hd h).isGLB,iff_of_true (optimum hd h).1 h.ne⟩
  · subst d
    norm_num
    exact critical
  · rw [max_eq_right (by linarith : 1-2*d ≤ 0)]
    exact ⟨(attains h).isGLB,iff_of_true (attains h).1 h.ne'⟩

#print axioms signTwin
#print axioms attains
#print axioms full
end
end ConjectureLab.Brocard.Spill
