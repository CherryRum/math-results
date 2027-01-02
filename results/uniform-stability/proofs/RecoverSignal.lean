import BandControl

open Real Set MeasureTheory
open scoped FourierTransform

namespace ConjectureLab.Brocard.Spill
noncomputable section

/-- Recover the uniform signal error from the uniform spectral error. -/
theorem recoverSignal {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0)
    {d Y : ℝ} (hd : 0 < d) (hu : d < 1/2) (hy : 0 ≤ Y)
    (bd : ∀ t, ‖𝓕 f t - (𝓕 (window d) t) / ↑(sin (2*π*d))‖ ≤ Y) :
    ∀ x : ℝ, ‖f x - window d x / ↑(sin (2*π*d))‖ ≤ 2*Y := by
  let a := (sin (2*π*d))⁻¹
  have eq (z : ℂ) : a • z = z / ↑(sin (2*π*d)) := by
    rw [Complex.real_smul, div_eq_mul_inv, mul_comm]
    simp [a]
  have wi := window_int hd hu
  have wc : Continuous (f - a • window d) := hc.sub (continuous_const.smul (cont d))
  have wz (t : ℝ) (ht : 1 ≤ |t|) : 𝓕 (f - a • window d) t = 0 := by
    rw [lincomb hi wi, hz t ht, transform hd hu, arc_zero d t ht, smul_zero, sub_zero]
  have wb (t : ℝ) : ‖𝓕 (f - a • window d) t‖ ≤ Y := by
    rw [lincomb hi wi, eq]
    exact bd t
  intro x
  simpa only [Pi.sub_apply, Pi.smul_apply, eq] using
    (bandControl wc (hi.sub (wi.smul a)) wz hy wb).1 x

/-- The mass-one reference spectrum is uniformly bounded. -/
lemma referenceBound {d : ℝ} (hd : 0 < d) (hu : d < 1/2) (t : ℝ) :
    ‖(𝓕 (window d) t) / ↑(sin (2*π*d))‖ ≤ 1 / sin (2*π*d) := by
  have hs := (sharp hd hu).2.1
  rw [transform hd hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  rw [arc, Complex.norm_real, Real.norm_eq_abs]
  exact abs_sin_le_one _

/-- A bandlimited integrable signal has a point of largest spectral magnitude. -/
lemma peakExists {f : ℝ → ℂ} (hi : Integrable f)
    (hz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0) :
    ∃ u : ℝ, ∀ t : ℝ, ‖𝓕 f t‖ ≤ ‖𝓕 f u‖ := by
  have co : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  obtain ⟨u, _, h⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) co.norm.continuousOn
  refine ⟨u, fun t => ?_⟩
  by_cases ht : 1 ≤ |t|
  · rw [hz t ht, norm_zero]
    exact norm_nonneg _
  exact h (abs_le.mp (le_of_not_ge ht))

#print axioms recoverSignal
#print axioms referenceBound
#print axioms peakExists

end
end ConjectureLab.Brocard.Spill
