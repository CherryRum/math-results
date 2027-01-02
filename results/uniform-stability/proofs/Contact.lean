import Parameter

open Real Set MeasureTheory
namespace ConjectureLab.Brocard.Spill

/-- An affine minorant on an open interval is charged to the total error budget. -/
private lemma affineBudget {w : ℝ → ℝ} {u v c m D : ℝ}
    (huv : u ≤ v) (hw : Integrable w) (hw0 : ∀ x, 0 ≤ w x)
    (hD : (∫ x, w x) ≤ D) (h : ∀ x ∈ Ioo u v, c + m * x ≤ w x) :
    (v - u) * c + m * ((v^2 - u^2) / 2) ≤ D := by
  have hi : IntervalIntegrable (fun x : ℝ => m * x) volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo huv
    (intervalIntegrable_const.add hi) hw.intervalIntegrable h
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_of_le huv] at hle
  exact hle.trans ((setIntegral_le_integral hw (.of_forall hw0)).trans hD)

/-- One-sided sign control and a bound on variation about the contact point.
    Neither measurability of f nor pointwise control of w at the contact is needed
    for the interval comparison. -/
theorem contactBound {f w : ℝ → ℝ} {a h L D : ℝ}
    (hh : 0 < h) (_hL : 0 ≤ L)
    (hLip : ∀ x ∈ Icc (a-h) (a+h), |f x - f a| ≤ L * |x-a|)
    (hw : Integrable w) (hw0 : ∀ x, 0 ≤ w x) (hD : (∫ x, w x) ≤ D)
    (hl : ∀ x ∈ Ioo (a-h) a, f x ≤ w x)
    (hr : ∀ x ∈ Ioo a (a+h), -f x ≤ w x) :
    |f a| ≤ D / h + L * h / 2 := by
  have hl' : ∀ x ∈ Ioo (a-h) a, f a - L*a + L*x ≤ w x := by
    intro x hx
    have hx' := hLip x ⟨hx.1.le, by linarith [hx.2]⟩
    rw [abs_of_neg (sub_neg.mpr hx.2)] at hx'
    linarith [(abs_le.mp hx').1, hl x hx]
  have hr' : ∀ x ∈ Ioo a (a+h), -f a + L*a + (-L)*x ≤ w x := by
    intro x hx
    have hx' := hLip x ⟨by linarith [hx.1], hx.2.le⟩
    rw [abs_of_pos (sub_pos.mpr hx.1)] at hx'
    linarith [(abs_le.mp hx').2, hr x hx]
  have h1 := affineBudget (sub_le_self a hh.le) hw hw0 hD hl'
  have h2 := affineBudget (le_add_of_nonneg_right hh.le) hw hw0 hD hr'
  rw [← sub_le_iff_le_add, le_div_iff₀ hh]
  rcases le_total 0 (f a) with hp | hn
  · rw [abs_of_nonneg hp]
    linarith only [h1]
  · rw [abs_of_nonpos hn]
    linarith only [h2]

/-- Optimize the contact estimate subject to the available radius. -/
theorem contactSqrt {f w : ℝ → ℝ} {a ρ L D : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Icc (a-ρ) (a+ρ), |f x - f a| ≤ L * |x-a|)
    (hw : Integrable w) (hw0 : ∀ x, 0 ≤ w x) (hD : (∫ x, w x) ≤ D)
    (hl : ∀ x ∈ Ioo (a-ρ) a, f x ≤ w x)
    (hr : ∀ x ∈ Ioo a (a+ρ), -f x ≤ w x) :
    |f a| ≤ √(2 * L * D) + D / ρ := by
  have hd : 0 ≤ D := (integral_nonneg hw0).trans hD
  have hdρ : 0 ≤ D / ρ := div_nonneg hd hρ.le
  have hs : 0 ≤ 2 * L * D := by positivity
  by_cases hbig : L * ρ ≤ |f a|
  · have hc := contactBound hρ hL hLip hw hw0 hD hl hr
    have h₁ : L * ρ / 2 ≤ D / ρ := by linarith
    have h₂ := (le_div_iff₀ hρ).mp h₁
    have h₃ : L * ρ ≤ √(2 * L * D) := by
      apply (Real.le_sqrt (mul_nonneg hL hρ.le) hs).mpr
      linarith only [mul_le_mul_of_nonneg_left h₂ hL]
    linarith [Real.sqrt_nonneg (2*L*D)]
  push Not at hbig
  obtain h0 | hp := (abs_nonneg (f a)).eq_or_lt
  · rw [← h0]
    positivity
  have hLp : 0 < L := lt_of_not_ge fun hn =>
    (hp.trans hbig).not_ge (mul_nonpos_of_nonpos_of_nonneg hn hρ.le)
  let h := |f a| / L
  have hh : 0 < h := div_pos hp hLp
  have hhρ : h ≤ ρ := (div_le_iff₀ hLp).mpr (by linarith)
  have ha : a - ρ ≤ a - h := by linarith
  have hb : a + h ≤ a + ρ := by linarith
  have hc := contactBound (f := f) (a := a) hh hL
    (fun x hx => hLip x ⟨ha.trans hx.1, hx.2.trans hb⟩) hw hw0 hD
    (fun x hx => hl x ⟨ha.trans_lt hx.1, hx.2⟩)
    (fun x hx => hr x ⟨hx.1, hx.2.trans_le hb⟩)
  have he : L * h = |f a| := mul_div_cancel₀ _ hLp.ne'
  rw [he, ← sub_le_iff_le_add, le_div_iff₀ hh] at hc
  apply le_add_of_le_of_nonneg _ hdρ
  apply (Real.le_sqrt (abs_nonneg _) hs).mpr
  have hm := mul_le_mul_of_nonneg_left hc hL
  linear_combination 2 * hm - |f a| * he

#print axioms contactBound
#print axioms contactSqrt
end ConjectureLab.Brocard.Spill
