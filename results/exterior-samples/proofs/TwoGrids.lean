import Beyond

open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform Topology
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1200000

/-- The two surviving frequencies in the Poisson formula for a modulated function. -/
def phase (x t : ℝ) : ℂ := Complex.exp (↑(-2 * π * x * t) * Complex.I)

def side (x : ℝ) : ℂ := fourier (-1) (x : UnitAddCircle)

theorem shiftedSum {f : ℝ → ℂ} (hc : Continuous f)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0)
    {x : ℝ} (hx : ∀ n : ℤ, n ≠ 0 → f (x+n) = 0)
    {t : ℝ} (lt : 0 ≤ t) (ut : t ≤ 1) :
    𝓕 f t + 𝓕 f (t-1) * side x = phase x t * f x := by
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
  rw [tsum_eq_single 0 (f := fun n : ℤ => g (x+n)) (fun n hn => by simp [g,hx n hn]),
      tsum_eq_sum (f := fun n : ℤ => 𝓕 g n * fourier n (x : UnitAddCircle))
        (s := ({0,-1} : Finset ℤ)) (fun n h => by rw [cuts n h,zero_mul])] at p
  simp only [Finset.sum_insert (by decide : (0:ℤ) ∉ ({-1} : Finset ℤ)),
    Finset.sum_singleton, fourier_zero, mul_one, Int.cast_zero, Int.cast_neg, Int.cast_one,
    shift, add_zero, ← sub_eq_add_neg] at p
  exact p.symm

theorem side_ne {d : ℝ} (hd : 0 < d) (hu : d < 1/2) : side d ≠ side (-d) := by
  have e (x : ℝ) : side x = Complex.exp (↑(-(2*π*x)) * Complex.I) := by
    unfold side
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  intro h
  rw [e,e] at h
  have a := congrArg Complex.im h
  simp only [Complex.exp_ofReal_mul_I_im, mul_neg, neg_neg, sin_neg] at a
  have p : 0 < sin (2*π*d) := sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [pi_pos])
  linarith

/-- A cardinal profile is fixed by its mass. The auxiliary spectra may be complex. -/
def Sparse (d : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, x = d ∨ x = -d → ∀ n : ℤ, n ≠ 0 → f (x+n) = 0

theorem interpolate {d : ℝ} (hd : 0 < d) (hu : d < 1/2)
    {f g : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0) (p : Sparse d f)
    (gc : Continuous g) (gi : Integrable g)
    {a : ℝ} (ha : 1 < a) (gg : g =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-a)))
    (gz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 g t = 0) (q : Sparse d g) :
    ∀ x : ℝ, 𝓕 g 0 * f x = 𝓕 f 0 * g x := by
  let D := fun t : ℝ => 𝓕 g 0 * 𝓕 f t - 𝓕 f 0 * 𝓕 g t
  have sample (x : ℝ) (hx : x = d ∨ x = -d) (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) :
      D t + D (t-1) * side x = 0 := by
    have sf (s : ℝ) := shiftedSum hc hb hf hz (p x hx) (t := s)
    have sg (s : ℝ) := shiftedSum gc ha gg gz (q x hx) (t := s)
    have fx := sf 0 le_rfl zero_le_one
    have gx := sg 0 le_rfl zero_le_one
    rw [hz (0-1) (by norm_num), zero_mul, add_zero] at fx
    rw [gz (0-1) (by norm_num), zero_mul, add_zero] at gx
    simp [phase] at fx gx
    have ef := sf t l u
    have eg := sg t l u
    rw [← fx] at ef
    rw [← gx] at eg
    unfold D
    linear_combination (𝓕 g 0) * ef - (𝓕 f 0) * eg
  have pair (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) : D t = 0 ∧ D (t-1) = 0 := by
    have h := sample d (.inl rfl) t l u
    have k := sample (-d) (.inr rfl) t l u
    have w : D (t-1) * (side d - side (-d)) = 0 := by
      rw [mul_sub, sub_eq_zero]
      exact add_left_cancel (h.trans k.symm)
    have w' := (mul_eq_zero.mp w).resolve_right (sub_ne_zero.mpr (side_ne hd hu))
    rw [w',zero_mul,add_zero] at h
    exact ⟨h,w'⟩
  have az (t : ℝ) : 𝓕 g 0 * 𝓕 f t = 𝓕 f 0 * 𝓕 g t := by
    by_cases h : 1 ≤ |t|
    · rw [hz t h,gz t h,mul_zero,mul_zero]
    apply sub_eq_zero.mp
    have ht := abs_lt.mp (lt_of_not_ge h)
    rcases le_total 0 t with z|z
    · exact (pair t z ht.2.le).1
    · have j := (pair (t+1) (by linarith) (by linarith)).2
      rwa [add_sub_cancel_right] at j
  have integ (k : ℝ → ℂ) (ki : Integrable k) (kz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 k t = 0) :
      Integrable (𝓕 k) := by
    have co : Continuous (𝓕 k) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ ki
    apply co.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    intro t ht
    exact abs_le.mp (le_of_not_gt fun h => ht (kz _ h.le))
  intro x
  have eq (k : ℝ → ℂ) (ck : Continuous k) (ik : Integrable k)
      (zk : ∀ t : ℝ, 1 ≤ |t| → 𝓕 k t = 0) :
      k x = 𝓕 (𝓕 k) (-x) := by
    rw [← Real.fourierInv_eq_fourier_neg, ck.fourierInv_fourier_eq ik (integ k ik zk)]
  rw [eq f hc hi hz,eq g gc gi gz,Real.fourier_real_eq_integral_exp_smul (𝓕 f),
    Real.fourier_real_eq_integral_exp_smul (𝓕 g),← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul]
  rw [mul_left_comm, az, mul_left_comm]

end
end ConjectureLab.Brocard.Spill
