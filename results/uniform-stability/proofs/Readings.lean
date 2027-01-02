import Parameter

open Real Set MeasureTheory
namespace ConjectureLab.Brocard.Spill
noncomputable section

/-- Positive observed heights, each weighted by the width of its interval. -/
def readings (n : ℕ) (h : ℝ) (y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, max (y i) 0 * h

private lemma affineMajorant {f : ℝ → ℝ} {u v c m : ℝ} (hc : Continuous f)
    (huv : u ≤ v) (h : ∀ x ∈ Icc u v, f x ≤ c + m*x) :
    (∫ x in u..v, f x) ≤ (v-u)*c + m*((v^2-u^2)/2) := by
  have hi : IntervalIntegrable (fun x : ℝ => m*x) volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on huv (hc.intervalIntegrable _ _)
    (intervalIntegrable_const.add hi) h
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_id] at hle
  exact hle

private lemma midpointCell {g : ℝ → ℝ} (hc : Continuous g) {L : ℝ}
    (hl : ∀ x y : ℝ, |g x - g y| ≤ L*|x-y|) (a : ℝ) {h : ℝ} (hh : 0 < h)
    {δ y : ℝ} (err : |g (a+h/2)-y| ≤ δ) :
    (∫ x in a..a+h, max (g x) 0) ≤ max y 0 * h + h*(δ+L*h/4) := by
  let m := a+h/2
  have hpos : Continuous (fun x => max (g x) 0) := hc.max continuous_const
  have cap (x : ℝ) : max (g x) 0 ≤ max y 0 + δ + L*|x-m| := by
    have h₁ := (abs_le.mp ((abs_max_sub_max_le_abs (g x) (g m) 0).trans (hl x m))).2
    have h₂ := (abs_le.mp ((abs_max_sub_max_le_abs (g m) y 0).trans err)).2
    linarith only [h₁, h₂]
  have h₁ := affineMajorant (c := max y 0 + δ + L*m) (m := -L) hpos
    (show a ≤ m by unfold m; linarith) (by
      intro x hx
      have hcap := cap x
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)] at hcap
      linarith only [hcap])
  have h₂ := affineMajorant (c := max y 0 + δ - L*m) (m := L) hpos
    (show m ≤ a+h by unfold m; linarith) (by
      intro x hx
      have hcap := cap x
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hcap
      linarith only [hcap])
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hpos.intervalIntegrable a m) (hpos.intervalIntegrable m (a+h))]
  unfold m at *
  linarith only [h₁, h₂]

/-- An upper bound for the positive part from noisy midpoint readings.
    The integral of the distance to a midpoint over a cell is h²/4. -/
lemma midpointCap {g : ℝ → ℝ} (hc : Continuous g) {L : ℝ}
    (hl : ∀ x y : ℝ, |g x - g y| ≤ L*|x-y|) (a : ℝ) {h : ℝ} (hh : 0 < h)
    {δ : ℝ} (_hδ : 0 ≤ δ) (n : ℕ) (y : ℕ → ℝ)
    (err : ∀ i : ℕ, i < n → |g (a+(i:ℝ)*h+h/2)-y i| ≤ δ) :
    (∫ x in Ioc a (a+(n:ℝ)*h), max (g x) 0) ≤ readings n h y + (n:ℝ)*h*(δ+L*h/4) := by
  let r (i : ℕ) := a+(i:ℝ)*h
  have hi (k : ℕ) (_hk : k < n) :
      IntervalIntegrable (fun x => max (g x) 0) volume (r k) (r (k+1)) :=
    (hc.max continuous_const).intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show r 0 = a by simp [r]] at hsum
  rw [← intervalIntegral.integral_of_le (show a ≤ a+(n:ℝ)*h by
    exact le_add_of_nonneg_right (by positivity)), ← hsum]
  calc
    _ ≤ ∑ i ∈ Finset.range n, (max (y i) 0 * h + h*(δ+L*h/4)) := by
      apply Finset.sum_le_sum
      intro i hi'
      rw [show r (i+1) = r i + h by unfold r; push_cast; ring]
      exact midpointCell hc hl (r i) hh (err i (Finset.mem_range.mp hi'))
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc (n:ℝ) h]
      rfl

#print axioms midpointCap
end
end ConjectureLab.Brocard.Spill
