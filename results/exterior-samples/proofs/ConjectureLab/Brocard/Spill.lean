module

public import ConjectureLab.Brocard.Bandwidth
public import ConjectureLab.Brocard.Prefix
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The optimal unavoidable positive mass outside a gap, in period-one
coordinates. The endpoint of a cell is not charged. -/
@[expose] public section
namespace ConjectureLab.Brocard.Spill
open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform
noncomputable section

def stripes (d : ℝ) : Set ℝ := Int.fract ⁻¹' Ioo d (1-d)

theorem outside {x d : ℝ} (hx : x ∈ stripes d) : d < |x| := by
  change d < Int.fract x ∧ Int.fract x < 1-d at hx
  by_cases h : 0 ≤ ⌊x⌋
  · have hp : 0 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h
    rw [Int.fract] at hx
    linarith [le_abs_self x]
  · have hn : (⌊x⌋ : ℝ) ≤ -1 := by exact_mod_cast (show ⌊x⌋ ≤ -1 by omega)
    rw [Int.fract] at hx
    linarith [neg_le_abs x]

/-- Integration by folding the real line onto one period. -/
theorem fold (g : ℝ → ℝ) (hg : Integrable g) :
    (∫ x, g x) = ∫ x in Ioc (0:ℝ) 1, ∑' n : ℤ, g (x+n) := by
  have h := hg.hasSum_intervalIntegral_comp_add_int.tsum_eq
  have hn := hg.norm.hasSum_intervalIntegral_comp_add_int.summable
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)] at h hn
  rw [← h]
  exact integral_tsum_of_summable_integral_norm
    (F := fun n : ℤ => fun x : ℝ => g (x+n))
    (fun i => (hg.comp_add_right (i:ℝ)).integrableOn) hn

theorem period {f : ℝ → ℂ} (hc : Continuous f) {b : ℝ} (hb : 1 < b)
    (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ n : ℤ, n ≠ 0 → 𝓕 f n = 0) (hm : 0 < (𝓕 f 0).re) (x : ℝ) :
    (∑' n : ℤ, (f (x+n)).re) = (𝓕 f 0).re := by
  have hn : Summable (fun n : ℤ => 𝓕 f n) :=
    summable_of_ne_finset_zero (s := {0}) (fun n h => hz n (by simpa using h))
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc hb hf hn x
  conv_rhs at hp => rw [tsum_eq_single 0 (fun n h => by rw [hz n h,zero_mul])]
  simp only [Int.cast_zero, fourier_zero, mul_one] at hp
  by_cases hs : Summable (fun n : ℤ => f (x+n))
  · rw [← Complex.re_tsum hs,hp]
  · rw [tsum_eq_zero_of_not_summable hs] at hp
    exact False.elim ((ne_of_gt hm) (by rw [← hp]; rfl))

/-- Exactly the mass in the periodic complementary strips. -/
theorem mass {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ n : ℤ, n ≠ 0 → 𝓕 f n = 0) (hm : 0 < (𝓕 f 0).re)
    {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/2) :
    (∫ x in stripes d, (f x).re) = (1-2*d)*(𝓕 f 0).re := by
  let g := (stripes d).indicator (fun x => (f x).re)
  have hs : MeasurableSet (stripes d) := measurable_fract measurableSet_Ioo
  have hg : Integrable g := hi.re.indicator hs
  have hsub : Ioo d (1-d) ⊆ Ioc (0:ℝ) 1 := by
    intro x hx
    exact ⟨hd.trans hx.1, hx.2.le.trans (by linarith)⟩
  rw [← integral_indicator hs]
  change (∫ x, g x) = _
  rw [fold g hg]
  have eq : ∀ x ∈ Ioc (0:ℝ) 1, (∑' n : ℤ, g (x+n)) =
      (Ioo d (1-d)).indicator (fun _ => (𝓕 f 0).re) x := by
    intro x hx
    have ha (n : ℤ) : x+n ∈ stripes d ↔ x ∈ Ioo d (1-d) := by
      simp only [stripes, mem_preimage, Int.fract_add_intCast]
      rcases hx.2.eq_or_lt with h | h
      · subst x
        rw [Int.fract_one]
        simp [hd.not_gt, show ¬ 1 < 1-d by linarith]
      rw [Int.fract_eq_self.mpr ⟨hx.1.le,h⟩]
    by_cases h : x ∈ Ioo d (1-d)
    · simp only [g, indicator_of_mem ((ha _).mpr h), indicator_of_mem h]
      exact period hc hb hf hz hm x
    · simp only [g, indicator_of_notMem (mt (ha _).mp h), indicator_of_notMem h, tsum_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc eq, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right hsub, setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (show 0 ≤ 1-d-d by linarith),smul_eq_mul]
  ring

theorem minimum {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ n : ℤ, n ≠ 0 → 𝓕 f n = 0) (hm : 0 < (𝓕 f 0).re)
    {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/2) :
    (1-2*d)*(𝓕 f 0).re ≤ ∫ x in {x : ℝ | d < |x|}, max (f x).re 0 := by
  rw [← mass hc hi hb hf hz hm hd hu]
  have hs : MeasurableSet (stripes d) := measurable_fract measurableSet_Ioo
  have hg : Integrable (fun x => max (f x).re 0) := hi.re.pos_part
  calc
    _ ≤ ∫ x in stripes d, max (f x).re 0 :=
      setIntegral_mono_on hi.re.integrableOn hg.integrableOn hs (fun _ _ => le_max_left _ _)
    _ ≤ _ := setIntegral_mono_set hg.integrableOn
      (.of_forall fun _ => le_max_right _ _) (.of_forall fun _ h => outside h)

/-- The sign test for the cosine numerator of the extremal kernel. -/
theorem stripes_iff {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/2) (x : ℝ) :
    x ∈ stripes d ↔ cos (2*π*x) < cos (2*π*d) := by
  let y := min (Int.fract x) (1 - Int.fract x)
  have ny : 0 ≤ y := le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)
  have uy : y ≤ 1/2 := by
    dsimp [y]
    rcases le_total (Int.fract x) (1/2) with h | h
    · exact min_le_of_left_le h
    · exact min_le_of_right_le (by linarith)
  have pos : 0 < 2*π := by linarith [pi_pos]
  have half (z : ℝ) (hz : z ≤ 1/2) : 2*π*z ≤ π := by
    linarith [mul_le_mul_of_nonneg_left hz pos.le]
  have eq : cos (2*π*x) = cos (2*π*y) := by
    have h : 2*π*x = 2*π*Int.fract x + (⌊x⌋:ℝ)*(2*π) := by rw [Int.fract]; ring
    rw [h,cos_add_int_mul_two_pi]
    dsimp [y]
    rcases le_total (Int.fract x) (1-Int.fract x) with h' | h'
    · rw [min_eq_left h']
    rw [min_eq_right h',mul_one_sub,cos_two_pi_sub]
  rw [eq, show x ∈ stripes d ↔ d < y from by
    change (d < Int.fract x ∧ Int.fract x < 1-d) ↔ d < min _ _
    rw [lt_min_iff,lt_sub_comm (a := Int.fract x)]]
  constructor
  · intro h
    exact cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg pos.le hd.le) (half y uy)
      (mul_lt_mul_of_pos_left h pos)
  · intro h
    exact lt_of_not_ge fun h' => h.not_ge (cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg pos.le ny) (half d hu) (mul_le_mul_of_nonneg_left h' pos.le))

/-- A positive multiple of this numerator on the exterior achieves equality.
Continuity, decay and the Fourier samples are separate hypotheses. -/
theorem tight {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ n : ℤ, n ≠ 0 → 𝓕 f n = 0) (hm : 0 < (𝓕 f 0).re)
    {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/2)
    (hsign : ∀ x : ℝ, d < |x| → ∃ c : ℝ, 0 < c ∧
      (f x).re = c * (cos (2*π*d) - cos (2*π*x))) :
    (∫ x in {x : ℝ | d < |x|}, max (f x).re 0) = (1-2*d)*(𝓕 f 0).re := by
  have hs : MeasurableSet (stripes d) := measurable_fract measurableSet_Ioo
  have ht : MeasurableSet {x : ℝ | d < |x|} := measurableSet_lt measurable_const continuous_abs.measurable
  rw [← mass hc hi hb hf hz hm hd hu, ← integral_indicator ht, ← integral_indicator hs]
  congr 1
  funext x
  by_cases hx : d < |x|
  · rw [indicator_of_mem (show x ∈ {x : ℝ | d < |x|} from hx)]
    obtain ⟨c,hc',he⟩ := hsign x hx
    by_cases hy : x ∈ stripes d
    · rw [indicator_of_mem hy,he,max_eq_left (mul_nonneg hc'.le
        (sub_nonneg.mpr ((stripes_iff hd hu x).mp hy).le))]
    · have h := le_of_not_gt (mt (stripes_iff hd hu x).mpr hy)
      rw [indicator_of_notMem hy,he,max_eq_right
        (mul_nonpos_of_nonneg_of_nonpos hc'.le (sub_nonpos.mpr h))]
  · rw [indicator_of_notMem (show x ∉ {x : ℝ | d < |x|} from hx),
      indicator_of_notMem (mt outside hx)]

/-- Layer integration for signed data. No ordering or sign condition on the data. -/
theorem layers (s : Finset ℝ) (f w : ℝ → ℝ) {B M : ℝ} (hB : 0 ≤ B)
    (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ B)
    (h : ∀ t ∈ Ioc 0 B, (∑ x ∈ s with t ≤ w x, f x) ≤ M) :
    (∑ x ∈ s, w x * f x) ≤ B*M := by
  let g (x : ℝ) := (Ioc 0 (w x)).indicator (fun _ : ℝ => f x)
  have hfin : volume (Ioc (0:ℝ) B) ≠ ⊤ := by simp [Real.volume_Ioc]
  have hi (x : ℝ) (_ : x ∈ s) : IntegrableOn (g x) (Ioc 0 B) :=
    (integrableOn_const hfin).indicator measurableSet_Ioc
  have hv (x : ℝ) (hx : x ∈ s) : (∫ t in Ioc 0 B, g x t) = w x * f x := by
    dsimp only [g]
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioc le_rfl (hw x hx).2),
      setIntegral_const, Real.volume_real_Ioc,sub_zero,max_eq_left (hw x hx).1,smul_eq_mul]
  have hb : (∫ t in Ioc 0 B, ∑ x ∈ s, g x t) ≤ ∫ _ in Ioc (0:ℝ) B, M := by
    apply setIntegral_mono_on (integrable_finsetSum s hi) (integrableOn_const hfin) measurableSet_Ioc
    intro t ht
    simpa [g, Set.indicator, ht.1, Finset.sum_filter] using h t ht
  rw [integral_finsetSum s hi,Finset.sum_congr rfl hv,setIntegral_const,
    Real.volume_real_Ioc,sub_zero,max_eq_left hB,smul_eq_mul] at hb
  exact hb

/-- A large signed average with interval superlevel sets forces a large segment sum. -/
theorem segment (s : Finset ℝ) (f w : ℝ → ℝ) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ B)
    (hu : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≤ y → y ≤ z → min (w x) (w z) ≤ w y)
    (h : B*M < ∑ x ∈ s, w x * f x) :
    ∃ a ∈ s, ∃ b ∈ s, a ≤ b ∧ 0 < w a ∧ 0 < w b ∧
      M < ∑ x ∈ s with a ≤ x ∧ x ≤ b, f x := by
  by_contra! hn
  apply h.not_ge (layers s f w hB hw ?_)
  intro t ht
  let v := s.filter (fun x => t ≤ w x)
  by_cases ne : v.Nonempty
  · let a := v.min' ne
    let b := v.max' ne
    have ha : a ∈ s ∧ t ≤ w a := Finset.mem_filter.mp (v.min'_mem ne)
    have hb : b ∈ s ∧ t ≤ w b := Finset.mem_filter.mp (v.max'_mem ne)
    have he : v = s.filter (fun x => a ≤ x ∧ x ≤ b) := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, v.min'_le x hx, v.le_max' x hx⟩
      · intro hx
        obtain ⟨hx₁,hx₂,hx₃⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx₁,
          (le_min ha.2 hb.2).trans (hu a ha.1 x hx₁ b hb.1 hx₂ hx₃)⟩
    change (∑ x ∈ v, f x) ≤ M
    rw [he]
    exact hn a ha.1 b hb.1 (v.min'_le b (v.max'_mem ne)) (ht.1.trans_le ha.2) (ht.1.trans_le hb.2)
  · change (∑ x ∈ v, f x) ≤ M
    simpa [Finset.not_nonempty_iff_eq_empty.mp ne] using hM

/-- The cosine taper on its support. The parameter a is the end of the plateau. -/
def taper (a d t : ℝ) : ℝ := cos (d * max 0 (t - a))

theorem large_prefix (s : Finset ℝ) (f : ℝ → ℝ) {a d h M : ℝ}
    (hd : 0 ≤ d) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hr : ∀ x ∈ s, d*(h*x-a) ≤ π/2)
    (hl : M < ∑ x ∈ s, taper a d (h*x) * f x) :
    ∃ b ∈ s, M < ∑ x ∈ s with x ≤ b, f x := by
  have H (x : ℝ) (hx : x ∈ s) : d * max 0 (h*x-a) ≤ π/2 := by
    rw [mul_max_of_nonneg _ _ hd,mul_zero]
    exact max_le (by linarith [pi_pos]) (hr x hx)
  by_contra! hn
  refine hl.not_ge (le_trans (Prefix.abel s f hM hn (fun x => taper a d (h*x)) 1
    zero_le_one ?_ ?_) (one_mul M).le)
  · intro x hx
    exact ⟨cos_nonneg_of_mem_Icc ⟨(by linarith [pi_pos] : -(π/2) ≤ 0).trans
      (mul_nonneg hd (le_max_left _ _)), H x hx⟩,cos_le_one _⟩
  · intro x _ y hy hxy
    apply cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hd (le_max_left _ _))
      ((H y hy).trans (by linarith [pi_pos]))
    exact mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (sub_le_sub (mul_le_mul_of_nonneg_left hxy hh) le_rfl)) hd

end
end ConjectureLab.Brocard.Spill
