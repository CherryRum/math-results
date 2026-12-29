module

public import ConjectureLab.Brocard.Spill
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A concrete extremizer in the period-one normalization. Its mass is
sin (2πd), and division by this positive number gives mass one. -/
@[expose] public section
namespace ConjectureLab.Brocard.Spill
open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform
noncomputable section

/-- The frequency function vanishes at and beyond the endpoints ±1. -/
def arc (d t : ℝ) : ℂ := ↑(sin (2*π*d * max 0 (1-|t|)))

def window (d : ℝ) : ℝ → ℂ := 𝓕 (arc d)

theorem arc_cont (d : ℝ) : Continuous (arc d) := by unfold arc; fun_prop

theorem arc_zero (d t : ℝ) (h : 1 ≤ |t|) : arc d t = 0 := by
  simp [arc,max_eq_left (sub_nonpos.mpr h)]

theorem arc_int (d : ℝ) : Integrable (arc d) := by
  apply (arc_cont d).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (arc_zero d x h.le))

theorem cont (d : ℝ) : Continuous (window d) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (arc_int d)

def cosineIntegral (b c : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, sin (b*(1-t)) * cos (c*t)

theorem evaluate (b c : ℝ) :
    (b^2-c^2) * cosineIntegral b c = b*(cos c - cos b) := by
  let F := fun t : ℝ => b*cos (b*(1-t))*cos (c*t) - c*sin (b*(1-t))*sin (c*t)
  have h (t : ℝ) : HasDerivAt F ((b^2-c^2)*(sin (b*(1-t)) * cos (c*t))) t := by
    have h₁ := ((hasDerivAt_id' t).const_sub 1).const_mul b
    have h₂ := (hasDerivAt_id' t).const_mul c
    dsimp [F]
    convert ((h₁.cos.const_mul b).fun_mul h₂.cos).sub
      ((h₁.sin.const_mul c).fun_mul h₂.sin) using 1
    ring
  unfold cosineIntegral
  rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
        (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [F]
  ring

theorem window_real (d x : ℝ) :
    window d x = ↑(2 * cosineIntegral (2*π*d) (2*π*x)) := by
  let g := fun t : ℝ => Complex.exp (↑(-2 * π * t * x) * Complex.I) * arc d t
  have hg : Continuous g := by unfold g; have := arc_cont d; fun_prop
  have hs : Function.support g ⊆ Ioc (-1) 1 := by
    intro t ht
    have h : |t| < 1 := lt_of_not_ge fun h => ht (by simp [g,arc_zero _ _ h])
    exact ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  have h : window d x = ∫ t in (0:ℝ)..1, g (-t) + g t := by
    unfold window
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
      intervalIntegral.integral_add (f := fun t => g (-t)) ((hg.comp continuous_neg).intervalIntegrable _ _)
        (hg.intervalIntegrable _ _),intervalIntegral.integral_comp_neg,neg_zero,
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  rw [h]
  unfold cosineIntegral
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  have hneg : -2 * π * (-t) * x = 2 * π * x * t := by ring
  have hpos : -2 * π * t * x = -(2 * π * x * t) := by ring
  simp only [g,arc,abs_neg,abs_of_nonneg ht.1,max_eq_right (sub_nonneg.mpr ht.2),
    hneg,hpos]
  simp only [Complex.exp_mul_I,Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_sin,Complex.ofReal_ofNat]
  ring

theorem exterior {d x : ℝ} (hd : 0 < d) (hx : d < |x|) :
    window d x = ↑(d / (π * (x^2 - d^2)) * (cos (2*π*d) - cos (2*π*x))) := by
  have hp : 0 < x^2-d^2 := sub_pos.mpr (by
    rw [← sq_abs x]
    exact pow_lt_pow_left₀ hx hd.le (by decide))
  rw [window_real]
  congr 1
  have H := evaluate (2*π*d) (2*π*x)
  field_simp
  apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
  linear_combination -H

theorem bound {d : ℝ} (hd : 0 < d) (hu : d < 1/2) {x : ℝ} (hx : 1 ≤ |x|) :
    ‖window d x‖ ≤ 2 * (1 + x^2)⁻¹ := by
  have h₁ : 1 ≤ x^2 := by nlinarith [sq_abs x]
  have h₂ : d^2 < 1/4 := by nlinarith
  have hp : 0 < x^2 - d^2 := by linarith
  have hk : d / (π * (x^2 - d^2)) ≤ (1+x^2)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr two_le_pi) hp.le,
      mul_pos (show 0 < 1/2-d by linarith) (show 0 < 1+x^2 by positivity)]
  rw [exterior hd (by linarith : d < |x|), Complex.norm_real, norm_eq_abs, abs_mul,
    abs_of_pos (show 0 < d / (π * (x^2 - d^2)) by positivity),mul_comm (2:ℝ) ((1+x^2)⁻¹)]
  apply mul_le_mul hk _ (abs_nonneg _) (by positivity)
  exact (abs_sub _ _).trans (by linarith [abs_cos_le_one (2*π*d),abs_cos_le_one (2*π*x)])

theorem decay {d : ℝ} (hd : 0 < d) (hu : d < 1/2) :
    window d =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  apply IsBigO.of_bound 2
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1:ℝ))] with x hx
  rw [norm_eq_abs] at hx
  apply (bound hd hu hx).trans
  rw [Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs, norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (x^2)⁻¹)]
  have h : 0 < x^2 := by nlinarith [sq_abs x]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h (by linarith)) (by norm_num)

theorem window_int {d : ℝ} (hd : 0 < d) (hu : d < 1/2) : Integrable (window d) := by
  rw [integrable_iff_integrableAtFilter_cocompact]
  refine ⟨⟨{x : ℝ | 1 ≤ ‖x‖}, tendsto_norm_cocompact_atTop.eventually
    (eventually_ge_atTop 1), ?_⟩, (cont d).locallyIntegrable⟩
  unfold IntegrableOn
  apply (integrable_inv_one_add_sq.const_mul 2).integrableOn.integrable.mono'
  · exact (cont d).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_id.norm)] with x hx
    exact bound hd hu (by simpa [Real.norm_eq_abs] using hx)

theorem transform {d : ℝ} (hd : 0 < d) (hu : d < 1/2) :
    𝓕 (window d) = arc d := by
  have h := (arc_cont d).fourierInv_fourier_eq (arc_int d) (window_int hd hu)
  funext t
  have hh := congrFun h (-t)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg] at hh
  simpa [arc, window] using hh

/-- Sharpness for every gap smaller than the sampling period, with no assumed
transform identity, decay condition, or sign hypothesis on the witness. -/
theorem sharp {d : ℝ} (hd : 0 < d) (hu : d < 1/2) :
    (𝓕 (window d) 0).re = sin (2*π*d) ∧ 0 < sin (2*π*d) ∧
    (∀ t : ℝ, 1 ≤ |t| → 𝓕 (window d) t = 0) ∧
    (∫ x in {x : ℝ | d < |x|}, max (window d x).re 0) = (1-2*d)*sin (2*π*d) := by
  have hm : (𝓕 (window d) 0).re = sin (2*π*d) := by
    rw [transform hd hu]
    simp only [arc,abs_zero,sub_zero,max_eq_right zero_le_one,mul_one,Complex.ofReal_re]
  have hp : 0 < sin (2*π*d) := sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [pi_pos])
  have hz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 (window d) t = 0 := by
    rw [transform hd hu]
    exact arc_zero d
  refine ⟨hm,hp,hz,?_⟩
  rw [← hm]
  apply tight (cont d) (window_int hd hu) (by norm_num : (1:ℝ) < 2)
    (decay hd hu) _ (hm.symm ▸ hp) hd hu.le
  · intro x hx
    have hx' : 0 < x^2-d^2 := sub_pos.mpr (by
      rw [← sq_abs x]
      exact pow_lt_pow_left₀ hx hd.le (by decide))
    exact ⟨_, (by positivity : 0 < d / (π * (x^2 - d^2))),
      by rw [exterior hd hx, Complex.ofReal_re]⟩
  · intro n hn
    apply hz
    rw [← Int.cast_abs]
    exact_mod_cast (show 1 ≤ |n| by have := abs_pos.mpr hn; omega)

/-- Exterior positive mass divided by the total mass. -/
def ratios (d : ℝ) : Set ℝ :=
  {r | ∃ f : ℝ → ℂ, Continuous f ∧ Integrable f ∧ (∀ x, (f x).im = 0) ∧
    (∃ b : ℝ, 1 < b ∧ f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b))) ∧
    (∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0) ∧ 0 < (𝓕 f 0).re ∧
    (∫ x in {x : ℝ | d < |x|}, max (f x).re 0) / (𝓕 f 0).re = r}

/-- Exact optimization over all real integrable windows of the prescribed
bandwidth and decay. No number theoretic hypothesis is needed. -/
theorem optimum {d : ℝ} (hd : 0 < d) (hu : d < 1/2) :
    IsLeast (ratios d) (1-2*d) := by
  constructor
  · obtain ⟨hm,hp,hz,he⟩ := sharp hd hu
    refine ⟨window d,cont d,window_int hd hu,?_,⟨2,by norm_num,decay hd hu⟩,
      hz, hm.symm ▸ hp, ?_⟩
    · intro x
      rw [window_real,Complex.ofReal_im]
    · rw [he,hm,mul_div_cancel_right₀ _ hp.ne']
  · rintro r ⟨f,hc,hi,_,⟨b,hb,hf⟩,hz,hm,rfl⟩
    apply (le_div_iff₀ hm).mpr
    apply minimum hc hi hb hf _ hm hd hu.le
    intro n hn
    apply hz
    rw [← Int.cast_abs]
    exact_mod_cast (show 1 ≤ |n| by have := abs_pos.mpr hn; omega)

end
end ConjectureLab.Brocard.Spill
