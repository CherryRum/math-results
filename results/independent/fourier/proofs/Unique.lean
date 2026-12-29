import TwoGrids

open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform Topology
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1200000

/-- Equality pins the signs on BOTH open pieces, not just almost everywhere. -/
theorem equalitySigns {d : ℝ} (hd : 0 < d) (hu : d < 1/2)
    {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (tightness : (∫ x in {x : ℝ | d < |x|}, max (f x).re 0) =
      ∫ x in stripes d, (f x).re) :
    ∀ y : ℝ, d < |y| →
      (cos (2*π*y) < cos (2*π*d) → 0 ≤ (f y).re) ∧
      (cos (2*π*d) < cos (2*π*y) → (f y).re ≤ 0) := by
  let E := {x : ℝ | d < |x|}
  let p := fun x => max (f x).re 0
  let r := fun x => (f x).re
  let D := fun x => E.indicator p x - (stripes d).indicator r x
  have es : IsOpen E := isOpen_lt continuous_const continuous_id.abs
  have ms : MeasurableSet (stripes d) := measurable_fract measurableSet_Ioo
  have ip : Integrable p := hi.re.pos_part
  have a := ip.indicator es.measurableSet
  have b : Integrable ((stripes d).indicator r) := hi.re.indicator ms
  have nn : 0 ≤ D := by
    intro x
    apply sub_nonneg.mpr
    by_cases j : x ∈ stripes d
    · rw [indicator_of_mem j, indicator_of_mem (show x ∈ E from outside j)]
      exact le_max_left _ _
    rw [indicator_of_notMem j]
    by_cases e : x ∈ E
    · rw [indicator_of_mem e]
      exact le_max_right _ _
    rw [indicator_of_notMem e]
  have z : (∫ x, D x) = 0 := by
    unfold D
    rw [integral_sub a b,integral_indicator es.measurableSet,integral_indicator ms]
    exact sub_eq_zero.mpr tightness
  have ae := (integral_eq_zero_iff_of_nonneg nn (a.sub b)).mp z
  have cp : Continuous p := by unfold p; fun_prop
  have cr : Continuous r := by unfold r; fun_prop
  have cc : Continuous (fun x : ℝ => cos (2*π*x)) := by fun_prop
  intro y hy
  constructor
  · intro ly
    let U := {x : ℝ | cos (2*π*x) < cos (2*π*d)}
    have op : IsOpen U := isOpen_lt cc continuous_const
    have hh : p =ᵐ[volume.restrict U] r := by
      filter_upwards [ae_restrict_mem op.measurableSet, ae_restrict_of_ae ae] with x hx h
      have j := (stripes_iff hd hu.le x).mpr hx
      unfold D at h
      rw [indicator_of_mem j, indicator_of_mem (show x ∈ E from outside j)] at h
      exact sub_eq_zero.mp h
    exact (le_max_right _ _).trans (le_of_eq
      (Measure.eqOn_open_of_ae_eq hh op cp.continuousOn cr.continuousOn (show y ∈ U from ly)))
  · intro ly
    let U := E ∩ {x : ℝ | cos (2*π*d) < cos (2*π*x)}
    have op : IsOpen U := es.inter (isOpen_lt continuous_const cc)
    have hh : p =ᵐ[volume.restrict U] 0 := by
      filter_upwards [ae_restrict_mem op.measurableSet, ae_restrict_of_ae ae] with x hx h
      have j : x ∉ stripes d := fun w =>
        (show cos (2*π*d) < cos (2*π*x) from hx.2).not_ge ((stripes_iff hd hu.le x).mp w).le
      unfold D at h
      rw [indicator_of_notMem j, indicator_of_mem hx.1,sub_zero] at h
      exact h
    exact (le_max_left _ _).trans (le_of_eq
      (Measure.eqOn_open_of_ae_eq hh op cp.continuousOn continuous_zero.continuousOn
        (show y ∈ U from ⟨hy,ly⟩)))

/-- A change of sign at d forces a zero, with either orientation of the line. -/
theorem changeSign {d : ℝ} (hd : 0 < d) (hu : d < 1/2)
    {f : ℝ → ℂ} (hc : Continuous f) (hr : ∀ x, (f x).im = 0)
    (sg : ∀ y : ℝ, d < |y| →
      (cos (2*π*y) < cos (2*π*d) → 0 ≤ (f y).re) ∧
      (cos (2*π*d) < cos (2*π*y) → (f y).re ≤ 0))
    (v : ℝ → ℝ) (cv : Continuous v) (ext : d < |v d|)
    (ce : ∀ y, cos (2*π*v y) = cos (2*π*y)) : f (v d) = 0 := by
  have nb : ∀ᶠ y in 𝓝 d, d < |v y| :=
    continuousAt_const.eventually_lt cv.abs.continuousAt ext
  have co : Continuous (fun y => (f (v y)).re) := by fun_prop
  have he : (f (v d)).re = 0 := by
    rcases lt_trichotomy (f (v d)).re 0 with k|k|k
    · have neg : ∀ᶠ y in 𝓝 d, (f (v y)).re < 0 :=
        co.continuousAt.eventually_lt continuousAt_const k
      obtain ⟨y,dy,ou,ny,uy⟩ := ((frequently_gt_nhds d).and_eventually
        (nb.and (neg.and (gt_mem_nhds hu)))).exists
      apply False.elim
      apply ny.not_ge
      apply (sg _ ou).1
      rw [ce]
      exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
        (mul_lt_mul_of_pos_left dy (by positivity))
    · exact k
    · have pos : ∀ᶠ y in 𝓝 d, 0 < (f (v y)).re :=
        continuousAt_const.eventually_lt co.continuousAt k
      obtain ⟨y,dy,ou,py,ly⟩ := ((frequently_lt_nhds d).and_eventually
        (nb.and (pos.and (lt_mem_nhds hd)))).exists
      apply False.elim
      apply py.not_ge
      apply (sg _ ou).2
      rw [ce]
      exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
        (mul_lt_mul_of_pos_left dy (by positivity))
  exact Complex.ext he (hr _)

/-- The two lattices are forced by equality in the exterior positive-part bound. -/
theorem forcedSamples {d : ℝ} (hd : 0 < d) (hu : d < 1/2)
    {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f) (hr : ∀ x, (f x).im = 0)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0) (hm : 0 < (𝓕 f 0).re)
    (eq : (∫ x in {x : ℝ | d < |x|}, max (f x).re 0) / (𝓕 f 0).re = 1-2*d) :
    Sparse d f := by
  have hz' (n : ℤ) (hn : n ≠ 0) : 𝓕 f (n:ℝ) = 0 := by
    apply hz
    rw [← Int.cast_abs]
    exact_mod_cast (show 1 ≤ |n| by have := abs_pos.mpr hn; omega)
  have sg := equalitySigns hd hu hc hi
    (((div_eq_iff hm.ne').mp eq).trans (mass hc hi hb hf hz' hm hd hu.le).symm)
  intro x hx n hn
  have e : d < |x+n| := by
    by_cases h : 0 < n
    · have l : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      rcases hx with hx|hx <;> linarith [le_abs_self (x+(n:ℝ))]
    · have l : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      rcases hx with hx|hx <;> linarith [neg_le_abs (x+(n:ℝ))]
  have tr (y : ℝ) : cos (2*π*(y+n)) = cos (2*π*y) := by
    rw [show 2*π*(y+n) = 2*π*y + (n:ℝ)*(2*π) by ring,cos_add_int_mul_two_pi]
  rcases hx with rfl|rfl
  · exact changeSign hd hu hc hr sg (fun y => y+n) (by fun_prop) e tr
  · apply changeSign hd hu hc hr sg (fun y => -y+n) (by fun_prop) e
    intro y
    rw [tr,mul_neg,cos_neg]

/-- No symmetry hypothesis. Positive scaling is the only possible ambiguity. -/
theorem uniqueSubcritical {d : ℝ} (hd : 0 < d) (hu : d < 1/2)
    {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f) (hr : ∀ x, (f x).im = 0)
    (dec : ∃ b : ℝ, 1 < b ∧ f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0) (hm : 0 < (𝓕 f 0).re)
    (eq : (∫ x in {x : ℝ | d < |x|}, max (f x).re 0) / (𝓕 f 0).re = 1-2*d) :
    0 < (𝓕 f 0).re / sin (2*π*d) ∧
    ∀ x : ℝ, f x = ↑((𝓕 f 0).re / sin (2*π*d)) * window d x := by
  obtain ⟨b,hb,hf⟩ := dec
  obtain ⟨mw,sw,zw,ew⟩ := sharp hd hu
  have h2 : (1:ℝ) < 2 := by norm_num
  have pw : Sparse d (window d) := by
    apply forcedSamples hd hu (cont d) (window_int hd hu) _ h2 (decay hd hu) zw
      (mw.symm ▸ sw)
    · rw [ew,mw,mul_div_cancel_right₀ _ sw.ne']
    · intro x
      rw [window_real,Complex.ofReal_im]
  have pf := forcedSamples hd hu hc hi hr hb hf hz hm eq
  have iden := interpolate hd hu hc hi hb hf hz pf (cont d) (window_int hd hu)
      h2 (decay hd hu) zw pw
  have v := shiftedSum hc hb hf hz (pf d (.inl rfl)) (t := 0) le_rfl zero_le_one
  rw [hz (0-1) (by norm_num),zero_mul,add_zero] at v
  simp [phase] at v
  have r : 𝓕 f 0 = ↑(𝓕 f 0).re := by
    rw [v]
    exact Complex.ext rfl (hr d)
  have w : 𝓕 (window d) 0 = ↑(sin (2*π*d)) := by
    rw [transform hd hu]
    simp [arc]
  refine ⟨div_pos hm sw,fun x => ?_⟩
  have l := iden x
  rw [w,r] at l
  rw [Complex.ofReal_div,div_mul_eq_mul_div]
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr sw.ne')).mpr ((mul_comm _ _).trans l)

#print axioms uniqueSubcritical
end
end ConjectureLab.Brocard.Spill
