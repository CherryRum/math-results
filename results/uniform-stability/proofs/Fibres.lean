import FoldError
open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform Topology
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1400000

variable {f : ℝ → ℂ} {d x t : ℝ}

lemma phase_norm (x t : ℝ) : ‖phase x t‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp_ofReal_mul_I]

lemma bandPair (F : UnitBand f) (x : ℝ) (lt : 0 ≤ t) (ut : t ≤ 1) :
    𝓕 f t + 𝓕 f (t-1)*side x = ∑' n : ℤ, phase (x+n) t * f (x+n) := by
  obtain ⟨b,hb,hf⟩ := F.decay
  have hc := F.cont
  have hz := F.cut
  let g := fun y => phase y t * f y
  have cg : Continuous g := by unfold g phase; fun_prop
  have dg : g =O[cocompact ℝ] (fun y : ℝ => |y| ^ (-b)) := by
    apply IsBigO.trans _ hf
    apply IsBigO.of_bound 1
    filter_upwards with y
    simp only [g,phase,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]
  have shift (u : ℝ) : 𝓕 g u = 𝓕 f (t+u) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [smul_eq_mul,g,phase,← mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  have cuts : ∀ n : ℤ, n ∉ ({0,-1} : Finset ℤ) → 𝓕 g (n:ℝ) = 0 := by
    intro n hn
    rw [shift]
    apply hz
    simp at hn
    by_cases h : 1 ≤ n
    · have h' : (1:ℝ) ≤ n := by exact_mod_cast h
      linarith [le_abs_self (t+(n:ℝ))]
    · have h' : (n:ℝ) ≤ -2 := by exact_mod_cast (show n ≤ -2 by omega)
      linarith [neg_le_abs (t+(n:ℝ))]
  have p := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable cg hb dg
    (summable_of_ne_finset_zero cuts) x
  rw [tsum_eq_sum (f := fun n : ℤ => 𝓕 g n * fourier n (x : UnitAddCircle))
        (s := ({0,-1} : Finset ℤ)) (fun n h => by rw [cuts n h,zero_mul])] at p
  simp only [Finset.sum_insert (by decide : (0:ℤ) ∉ ({-1} : Finset ℤ)),
    Finset.sum_singleton, fourier_zero, mul_one, Int.cast_zero, Int.cast_neg, Int.cast_one,
    shift, add_zero, ← sub_eq_add_neg] at p
  exact p.symm

/-- Off the central copy, the sign of the allowed part depends only on x. -/
lemma stripe_translate (hd : 0 < d) (hu : d < 1/2) (hx : |x| ≤ 1/2) (n : ℤ) :
    x+n ∈ stripes d ↔ d < |x| := by
  rw [stripes_iff hd hu.le,show 2*π*(x+n) = 2*π*x + (n:ℝ)*(2*π) by ring,
      cos_add_int_mul_two_pi,← cos_abs (2*π*x),abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  constructor
  · intro h
    by_contra! he
    exact h.not_ge (cos_le_cos_of_nonneg_of_le_pi
      (by positivity) (by nlinarith [pi_pos]) (by nlinarith [pi_pos]))
  · intro h
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      (mul_lt_mul_of_pos_left h (by positivity))

lemma residual_point (F : UnitBand f) (hd : 0 < d) (hu : d < 1/2)
    (hx : |x| ≤ 1/2) (t s : ℝ)
    (hs : (s = 1 ∧ d < |x|) ∨ (s = -1 ∧ |x| < d)) (n : ℤ) :
    ‖phase (x+n) t * f (x+n) - phase x t * f (x+n)‖ ≤
      4*wrong d f (x+n) + 2*s*((f (x+n)).re - (if n = 0 then (f x).re else 0)) := by
  by_cases hn : n = 0
  · subst n
    simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (wrong_bounds d f x).1
  rw [ite_eq_right hn,sub_zero]
  have he : d < |x+n| := by
    have ja := (abs_le.mp hx)
    by_cases np : 0 < n
    · have k : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith [le_abs_self (x+(n:ℝ))]
    · have k : (n:ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      linarith [neg_le_abs (x+(n:ℝ))]
  have fr : ‖f (x+n)‖ = |(f (x+n)).re| := by
    conv_lhs => rw [show f (x+n) = ↑(f (x+n)).re from Complex.ext rfl (F.real _)]
    rw [Complex.norm_real,Real.norm_eq_abs]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,phase_norm,phase_norm,one_mul,fr]
  unfold wrong
  rw [indicator_of_mem (show x+n ∈ {u : ℝ | d < |u|} from he)]
  have mk := stripe_translate hd hu hx n
  rcases hs with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rw [indicator_of_mem (mk.mpr h)]
    rcases le_total 0 (f (x+n)).re with z|z
    · rw [abs_of_nonneg z,max_eq_left z]; linarith
    · rw [abs_of_nonpos z,max_eq_right z]; linarith
  · rw [indicator_of_notMem (mt mk.mp h.not_gt)]
    rcases le_total 0 (f (x+n)).re with z|z
    · rw [abs_of_nonneg z,max_eq_left z]; linarith
    · rw [abs_of_nonpos z,max_eq_right z]; linarith

theorem residual (F : UnitBand f) (hd : 0 < d) (hu : d < 1/2)
    (hx : |x| ≤ 1/2) (lt : 0 ≤ t) (ut : t ≤ 1) (s : ℝ)
    (hs : (s = 1 ∧ d < |x|) ∨ (s = -1 ∧ |x| < d)) :
    ‖𝓕 f t + 𝓕 f (t-1)*side x - phase x t‖ ≤
      4*stacked d f x + 2*s*(1-(f x).re) := by
  let r : ℤ → ℝ := fun n => if n = 0 then (f x).re else 0
  have hr : HasSum r (f x).re := by
    simpa [r] using (hasSum_ite_eq (0:ℤ) (f x).re)
  have fs := (F.samples x).summable
  have fa : Summable (fun n : ℤ => phase (x+n) t * f (x+n)) := by
    apply fs.norm.of_norm_bounded
    intro n
    rw [norm_mul,phase_norm,one_mul]
  have fb := fs.mul_left (phase x t)
  have fr : Summable (fun n : ℤ => (f (x+n)).re) :=
    fs.norm.of_norm_bounded fun n => Complex.abs_re_le_norm _
  have fc : (∑' n : ℤ, (f (x+n)).re) = 1 := by
    rw [← Complex.re_tsum fs,(F.samples x).tsum_eq,Complex.one_re]
  have h := (norm_tsum_le_tsum_norm (fa.sub fb).norm).trans
    ((fa.sub fb).norm.tsum_le_tsum (residual_point F hd hu hx t s hs)
      (((wrong_sum F d x).mul_left 4).add ((fr.sub hr.summable).mul_left (2*s))))
  rw [fa.tsum_sub fb,tsum_mul_left,(F.samples x).tsum_eq,mul_one,
    ← bandPair F x lt ut, Summable.tsum_add ((wrong_sum F d x).mul_left 4)
      ((fr.sub hr.summable).mul_left (2*s)),tsum_mul_left,tsum_mul_left,
    fr.tsum_sub hr.summable,hr.tsum_eq,fc] at h
  exact h

#print axioms residual
end
end ConjectureLab.Brocard.Spill
