import Ray
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform Topology
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1200000

def bandPoly (m a b x : ℝ) := m + a*cos (2*π*x) + b*sin (2*π*x)

theorem threeModes {f : ℝ → ℂ} (hc : Continuous f) (hr : ∀ x, (f x).im = 0)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ n : ℤ, 2 ≤ |n| → 𝓕 f (n:ℝ) = 0) (x : ℝ) :
    (∑' n : ℤ, (f (x+n)).re) = bandPoly (𝓕 f 0).re ((𝓕 f 1).re + (𝓕 f (-1)).re)
      ((𝓕 f (-1)).im - (𝓕 f 1).im) x := by
  have cuts : ∀ n : ℤ, n ∉ ({-1,0,1} : Finset ℤ) → 𝓕 f n = 0 := by
    intro n h
    apply hz
    simp at h
    have h1 := le_abs_self n
    have h2 := neg_le_abs n
    omega
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc hb hf
    (summable_of_ne_finset_zero cuts) x
  rw [tsum_eq_sum (f := fun n : ℤ => 𝓕 f n * fourier n (x : UnitAddCircle))
    (s := ({-1,0,1} : Finset ℤ)) (fun n h => by rw [cuts n h, zero_mul])] at hp
  have em : fourier (-1) (x : UnitAddCircle) = Complex.exp (↑(-(2*π*x)) * Complex.I) := by
    rw [fourier_coe_apply]; congr 1; push_cast; ring
  have ep : fourier 1 (x : UnitAddCircle) = Complex.exp (↑(2*π*x) * Complex.I) := by
    rw [fourier_coe_apply]; congr 1; push_cast; ring
  have hreal (y : ℝ) : ((f y).re : ℂ) = f y :=
    Complex.ext rfl (hr y).symm
  have z : ↑(∑' n : ℤ, (f (x+n)).re) = ∑' n : ℤ, f (x+n) := by
    simp only [Complex.ofReal_tsum,hreal]
  have v := congrArg Complex.re (z.trans hp)
  simp only [Finset.sum_insert (by decide : (-1:ℤ) ∉ ({0,1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0:ℤ) ∉ ({1} : Finset ℤ)),Finset.sum_singleton,
    em,ep, fourier_zero, Int.cast_neg, Int.cast_one, Int.cast_zero,mul_one,Complex.ofReal_re,
    Complex.add_re,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    cos_neg,sin_neg] at v
  rw [v]
  unfold bandPoly
  ring

lemma intPoly (m a b d : ℝ) (hu : d ≤ 1/2) :
    (∫ x in Ioo d (1-d), bandPoly m a b x) =
      (1-2*d)*m - a * sin (2*π*d) / π := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (by linarith : d ≤ 1-d)]
  unfold bandPoly
  have e : 2*π*(1-d) = 2*π - 2*π*d := by ring
  rw [intervalIntegral.integral_add (by exact (by fun_prop : Continuous
    (fun x => m + a*cos (2*π*x))).intervalIntegrable _ _)
    (by exact (by fun_prop : Continuous (fun x => b*sin (2*π*x))).intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const
      (by exact (by fun_prop : Continuous (fun x => a*cos (2*π*x))).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left cos (by positivity : 2*π ≠ 0),
    intervalIntegral.integral_comp_mul_left sin (by positivity : 2*π ≠ 0),
    integral_cos,integral_sin,e,sin_two_pi_sub,cos_two_pi_sub]
  simp only [smul_eq_mul]
  ring

lemma massBand {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f) (hr : ∀ x, (f x).im = 0)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ n : ℤ, 2 ≤ |n| → 𝓕 f (n:ℝ) = 0)
    {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/2) :
    (∫ x in stripes d, (f x).re) = (1-2*d)*(𝓕 f 0).re -
      ((𝓕 f 1).re + (𝓕 f (-1)).re) * sin (2*π*d) / π := by
  let P := bandPoly (𝓕 f 0).re ((𝓕 f 1).re+(𝓕 f (-1)).re) ((𝓕 f (-1)).im-(𝓕 f 1).im)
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
      (Ioo d (1-d)).indicator P x := by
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
      exact threeModes hc hr hb hf hz x
    · simp only [g, indicator_of_notMem (mt (ha _).mp h), indicator_of_notMem h, tsum_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc eq, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right hsub]
  exact intPoly _ _ _ _ hu

theorem stripEstimate {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hr : ∀ x, (f x).im = 0)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ n : ℤ, 2 ≤ |n| → 𝓕 f (n:ℝ) = 0)
    {h : ℝ} (l : 0 ≤ h) (u : h ≤ 1/2) :
    h*(𝓕 f 0).re - ((𝓕 f 1).re + (𝓕 f (-1)).re) * (1-cos (π*h)) / π ≤
      ∫ x in {x : ℝ | 1/4 < |x|}, max (f x).re 0 := by
  let d := 1/4+h/2
  have dl : 0 < d := by unfold d; linarith
  have du : d ≤ 1/2 := by unfold d; linarith
  have s : stripes d ⊆ stripes (1/4) := by
    intro x hx
    change d < Int.fract x ∧ Int.fract x < 1-d at hx
    change 1/4 < Int.fract x ∧ Int.fract x < 1-1/4
    unfold d at hx
    constructor <;> linarith
  have ms (y : ℝ) : MeasurableSet (stripes y) := measurable_fract measurableSet_Ioo
  let U := stripes (1/4) \ stripes d
  have j : (∫ x in U, (f x).re) = h*(𝓕 f 0).re -
      ((𝓕 f 1).re + (𝓕 f (-1)).re) * (1-cos (π*h)) / π := by
    unfold U
    rw [setIntegral_sdiff (f := fun x => (f x).re) (ms d) hi.re.integrableOn s,
      massBand hc hi hr hb hf hz (by norm_num) (by norm_num),
      massBand hc hi hr hb hf hz dl du,show 2*π*(1/4) = π/2 by ring,
      show 2*π*d = π*h + π/2 by unfold d; ring,sin_pi_div_two,sin_add_pi_div_two]
    unfold d
    ring
  have ig : Integrable (fun x => max (f x).re 0) := hi.re.pos_part
  rw [← j]
  apply le_trans (setIntegral_mono_on hi.re.integrableOn ig.integrableOn
    ((ms _).diff (ms _)) (fun _ _ => le_max_left _ _))
  exact setIntegral_mono_set ig.integrableOn (.of_forall fun _ => le_max_right _ _)
    (.of_forall fun _ h => outside h.1)

lemma halfFourier (f : ℝ → ℂ) (t : ℝ) :
    𝓕 (fun y : ℝ => f (2*y)) t = (2:ℝ)⁻¹ • 𝓕 f (t/2) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have q := Measure.integral_comp_mul_left
    (fun x => Complex.exp (↑(-2 * π * x * (t/2)) * Complex.I) • f x) 2
  rw [abs_of_pos (by positivity : 0 < (2:ℝ)⁻¹)] at q
  refine Eq.trans ?_ q
  apply integral_congr_ae
  filter_upwards with x
  dsimp
  rw [show -2*π*(2*x)*(t/2) = -2*π*x*t by ring]

def outerMass (d : ℝ) (f : ℝ → ℂ) :=
  ∫ x in {x : ℝ | d < |x|}, max (f x).re 0

lemma halfOuter (f : ℝ → ℂ) :
    outerMass (1/4) (fun y => f (2*y)) = 2⁻¹ * outerMass (1/2) f := by
  have ms (d : ℝ) : MeasurableSet {x : ℝ | d < |x|} :=
    (isOpen_lt continuous_const continuous_id.abs).measurableSet
  unfold outerMass
  rw [← integral_indicator (ms _),← integral_indicator (ms _)]
  have q := Measure.integral_comp_mul_left
    ({x : ℝ | 1/2 < |x|}.indicator (fun x => max (f x).re 0)) 2
  rw [abs_of_pos (by positivity : 0 < (2:ℝ)⁻¹),smul_eq_mul] at q
  refine Eq.trans ?_ q
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : 1/4 < |x|
  · have hx : (1:ℝ)/2 < |2*x| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    exact (indicator_of_mem (show x ∈ {x : ℝ | 1/4 < |x|} from h) _).trans
      (indicator_of_mem (show 2*x ∈ {x : ℝ | 1/2 < |x|} from hx) (fun u => max (f u).re 0)).symm
  · have hx : ¬ (1:ℝ)/2 < |2*x| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    rw [indicator_of_notMem (show x ∉ {x : ℝ | 1/4 < |x|} from h),
      indicator_of_notMem (show 2*x ∉ {x : ℝ | 1/2 < |x|} from hx)]

/-- Even spectral component at half the bandwidth. -/
def halfMode (f : ℝ → ℂ) := ((𝓕 f (1/2)).re + (𝓕 f (-1/2)).re)/2

theorem criticalBound {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hr : ∀ x, (f x).im = 0)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0)
    {h : ℝ} (l : 0 ≤ h) (u : h ≤ 1/2) :
    h*(𝓕 f 0).re - 2*halfMode f * (1-cos (π*h)) / π ≤ outerMass (1/2) f := by
  let g := fun y : ℝ => f (2*y)
  have ig : Integrable g := hi.comp_mul_left' (by norm_num : (2:ℝ) ≠ 0)
  have cg : Continuous g := by unfold g; fun_prop
  have dg : g =O[cocompact ℝ] (fun y : ℝ => |y| ^ (-b)) := by
    apply (hf.comp_tendsto (tendsto_cocompact_mul_left₀ (by norm_num : (2:ℝ) ≠ 0))).trans
    apply IsBigO.of_bound ((2:ℝ)^(-b))
    filter_upwards with y
    simp only [Function.comp_apply,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      mul_rpow (by norm_num : (0:ℝ)≤2) (abs_nonneg y),norm_mul,Real.norm_of_nonneg
        (by positivity : (0:ℝ) ≤ 2^(-b)),le_refl]
  have cut (n : ℤ) (hn : 2 ≤ |n|) : 𝓕 g (n:ℝ) = 0 := by
    have kn : (2:ℝ) ≤ |(n:ℝ)| := by rw [← Int.cast_abs];exact_mod_cast hn
    have w : 1 ≤ |(n:ℝ)/2| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
    unfold g
    rw [halfFourier,hz _ w,smul_zero]
  have p := stripEstimate cg ig (fun x => hr _) hb dg cut l u
  change _ ≤ outerMass (1/4) g at p
  unfold g at p
  rw [halfOuter,halfFourier,halfFourier,halfFourier,zero_div] at p
  simp only [Complex.smul_re,smul_eq_mul] at p
  have z := mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 2)
  rw [show (2:ℝ) * (2⁻¹ * outerMass (1/2) f) = outerMass (1/2) f by ring] at z
  apply le_trans _ z
  unfold halfMode
  exact le_of_eq (by ring)

lemma cosineGap (x : ℝ) : 1-cos x ≤ x^2/2 := by
  have q := sq_le_sq.mpr (abs_sin_le_abs (x := x/2))
  have e := cos_two_mul' (x/2)
  rw [show (2:ℝ)*(x/2) = x by ring] at e
  nlinarith [sin_sq_add_cos_sq (x/2)]

theorem criticalProduct {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hr : ∀ x, (f x).im = 0)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0)
    (hm : 0 < (𝓕 f 0).re)
    (small : outerMass (1/2) f ≤ (𝓕 f 0).re / 4) :
    (𝓕 f 0).re ^ 2 ≤ 4*π*halfMode f * outerMass (1/2) f := by
  let E := outerMass (1/2) f
  let M := (𝓕 f 0).re
  have ep : 0 < E := by
    have enn : 0 ≤ E := integral_nonneg fun x => le_max_right _ _
    apply enn.lt_of_ne
    intro eq
    apply critical.2
    exact ⟨f,hc,hi,hr,⟨b,hb,hf⟩,hz,hm,by change E / _ = 0;rw [← eq,zero_div]⟩
  let t := 2 * E / M
  have ids : t*M = 2*E := div_mul_cancel₀ _ hm.ne'
  have tl : 0 ≤ t := div_nonneg (by positivity) hm.le
  have tu : t ≤ 1/2 := (div_le_iff₀ hm).mpr (by change 2 * E ≤ 1/2 * M; change E ≤ M/4 at small; linarith)
  have q := criticalBound hc hi hr hb hf hz tl tu
  change t*M - _ ≤ E at q
  rw [ids] at q
  have b1 : E*π ≤ 2*halfMode f * (1-cos (π*t)) :=
    (le_div_iff₀ pi_pos).mp (by linarith)
  have ap : 0 < halfMode f := by
    by_contra! n
    have a := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num : (0:ℝ) ≤ 2) n) (sub_nonneg.mpr (cos_le_one (π*t)))
    exact (mul_pos ep pi_pos).not_ge (b1.trans a)
  have b2 := b1.trans (mul_le_mul_of_nonneg_left (cosineGap (π*t)) (by positivity))
  change M ^ 2 ≤ 4 * π * halfMode f * E
  apply le_of_mul_le_mul_right _ (mul_pos ep pi_pos)
  calc
    M^2 * (E*π) ≤ M^2 * (2*halfMode f * ((π*t)^2/2)) :=
      mul_le_mul_of_nonneg_left b2 (sq_nonneg _)
    _ = π^2 * halfMode f * (t*M)^2 := by ring
    _ = _ := by rw [ids]; ring

#print axioms criticalBound
#print axioms criticalProduct
end
end ConjectureLab.Brocard.Spill
