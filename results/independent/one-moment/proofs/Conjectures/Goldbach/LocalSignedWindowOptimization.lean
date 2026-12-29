module
public import Mathlib

@[expose] public section
namespace LocalGoldbach.SignedWindowOptimization
open MeasureTheory Set intervalIntegral

noncomputable def thresholdWeight (b σ x : ℝ) : ℝ := if x ≤ b then -σ else σ

theorem threshold_weighted_integral {l b r σ : ℝ} (hl : l ≤ b) (hr : b ≤ r)
    (k : ℝ → ℝ) (hk : Continuous k) :
    IntervalIntegrable (fun x => thresholdWeight b σ x*k x) volume l r ∧
      (∫ x in l..r, thresholdWeight b σ x*k x) =
        -σ*(∫ x in l..b, k x)+σ*(∫ x in b..r, k x) := by
  have hleft : (uIoo l b).EqOn (fun x => -σ*k x)
      (fun x => thresholdWeight b σ x*k x) := by
    rw [uIoo_of_le hl]
    intro x hx
    simp [thresholdWeight, hx.2.le]
  have hright : (uIoo b r).EqOn (fun x => σ*k x)
      (fun x => thresholdWeight b σ x*k x) := by
    rw [uIoo_of_le hr]
    intro x hx
    simp [thresholdWeight, not_le_of_gt hx.1]
  have hc₁ : IntervalIntegrable (fun x => -σ*k x) volume l b :=
    (continuous_const.mul hk).intervalIntegrable _ _
  have hc₂ : IntervalIntegrable (fun x => σ*k x) volume b r :=
    (continuous_const.mul hk).intervalIntegrable _ _
  have hi₁ := hc₁.congr_uIoo hleft
  have hi₂ := hc₂.congr_uIoo hright
  refine ⟨hi₁.trans hi₂, ?_⟩
  rw [← integral_add_adjacent_intervals hi₁ hi₂,
    ← integral_congr_uIoo hleft, ← integral_congr_uIoo hright,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem threshold_integral {l b r σ : ℝ} (hl : l ≤ b) (hr : b ≤ r) :
    IntervalIntegrable (thresholdWeight b σ) volume l r ∧
      (∫ x in l..r, thresholdWeight b σ x) = σ*(l+r-2*b) := by
  have h := threshold_weighted_integral (σ := σ) hl hr (fun _ => (1:ℝ)) continuous_const
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h
  exact ⟨h.1, h.2.trans (by ring)⟩

/-- A two-coordinate linear bound on signed profiles. This is the support
inequality of the convex set of main terms and notch moments. -/
theorem boxed_window_dual {l r c : ℝ} {g k : ℝ → ℝ} (hlr : l ≤ r)
    (hg : IntervalIntegrable g volume l r) (hk : Continuous k)
    (hcap : ∀ x ∈ Icc l r, |g x| ≤ 1) :
    (∫ x in l..r, g x) ≤
      c*(∫ x in l..r, g x*k x)+(∫ x in l..r, |1-c*k x|) := by
  have hcont : Continuous (fun x => 1-c*k x) :=
    continuous_const.sub (continuous_const.mul hk)
  have he : (fun x => g x*(1-c*k x)) = (fun x => g x-c*(g x*k x)) := by
    funext x
    ring
  have hi := hg.mul_continuousOn hk.continuousOn
  have hmono := intervalIntegral.integral_mono_on hlr (hg.mul_continuousOn hcont.continuousOn)
    (hcont.abs.intervalIntegrable l r) (fun x hx => calc
      _ ≤ |g x*(1-c*k x)| := le_abs_self _
      _ = |g x| * |1-c*k x| := abs_mul _ _
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (hcap x hx))
  change (∫ x in l..r, g x*(1-c*k x)) ≤ (∫ x in l..r, |1-c*k x|) at hmono
  rw [he, intervalIntegral.integral_sub hg (hi.const_mul c), intervalIntegral.integral_const_mul] at hmono
  linarith

/-- If the notch kernel has a balanced level set, the sign threshold is an
attained optimizer. Both increasing and decreasing kernels are covered. -/
theorem threshold_optimal {l b r c σ : ℝ} {g k : ℝ → ℝ}
    (hl : l ≤ b) (hr : b ≤ r) (hσ : |σ|=1)
    (hg : IntervalIntegrable g volume l r) (hk : Continuous k)
    (hcap : ∀ x ∈ Icc l r, |g x| ≤ 1)
    (hzero : (∫ x in l..r, g x*k x)=0)
    (hbalance : (∫ x in l..b, k x)=(∫ x in b..r, k x))
    (hleft : ∀ x ∈ Icc l b, σ*(1-c*k x) ≤ 0)
    (hright : ∀ x ∈ Icc b r, 0 ≤ σ*(1-c*k x)) :
    (∫ x in l..r, g x) ≤ σ*(l+r-2*b) := by
  let D (x : ℝ) := 1-c*k x
  have hD : Continuous D := continuous_const.sub (continuous_const.mul hk)
  have he₁ : (∫ x in l..b, |D x|) = ∫ x in l..b, -σ*D x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    intro x hx
    change |D x| = -σ*D x
    have hh : |σ*D x| = |D x| := by rw [abs_mul, hσ, one_mul]
    rw [← hh, abs_of_nonpos (hleft x hx), neg_mul]
  have he₂ : (∫ x in b..r, |D x|) = ∫ x in b..r, σ*D x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr]
    intro x hx
    change |D x| = σ*D x
    have hh : |σ*D x| = |D x| := by rw [abs_mul, hσ, one_mul]
    rw [← hh, abs_of_nonneg (hright x hx)]
  have hDint (a b : ℝ) : (∫ x in a..b, D x) = b-a-c*(∫ x in a..b, k x) := by
    have h₁ : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume a b :=
      continuous_const.intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun x => c*k x) volume a b :=
      (continuous_const.mul hk).intervalIntegrable _ _
    unfold D
    rw [intervalIntegral.integral_sub h₁ h₂,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp
  have h := boxed_window_dual (c := c) (hl.trans hr) hg hk hcap
  rw [hzero, mul_zero, zero_add] at h
  change _ ≤ ∫ x in l..r, |D x| at h
  rw [← integral_add_adjacent_intervals (hD.abs.intervalIntegrable l b) (hD.abs.intervalIntegrable b r),
    he₁, he₂, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hDint, hDint, hbalance] at h
  exact h.trans (le_of_eq (by ring))

/-- The upper cap alone still gives a window-cost bound, allowing arbitrarily
large negative values. A positive cap can include the Mellin tilt. -/
theorem upper_cap_window_dual {l r c : ℝ} {g k B : ℝ → ℝ}
    (hlr : l ≤ r) (hg : IntervalIntegrable g volume l r) (hk : Continuous k)
    (hB : Continuous B) (hcap : ∀ x ∈ Icc l r, g x ≤ B x)
    (hD : ∀ x ∈ Icc l r, 0 ≤ 1-c*k x) :
    (∫ x in l..r, g x) ≤
      c*(∫ x in l..r, g x*k x)+(∫ x in l..r, B x*(1-c*k x)) := by
  have hc : Continuous (fun x => 1-c*k x) := continuous_const.sub (continuous_const.mul hk)
  have h := intervalIntegral.integral_mono_on hlr (hg.mul_continuousOn hc.continuousOn)
    ((hB.mul hc).intervalIntegrable l r) (fun x hx =>
      mul_le_mul_of_nonneg_right (hcap x hx) (hD x hx))
  have he : (fun x => g x*(1-c*k x)) = (fun x => g x-c*(g x*k x)) := by
    funext x
    ring
  change (∫ x in l..r, g x*(1-c*k x)) ≤ (∫ x in l..r, B x*(1-c*k x)) at h
  rw [he, intervalIntegral.integral_sub hg
    ((hg.mul_continuousOn hk.continuousOn).const_mul c), intervalIntegral.integral_const_mul] at h
  linarith

#print axioms threshold_weighted_integral
#print axioms threshold_optimal
#print axioms upper_cap_window_dual
end LocalGoldbach.SignedWindowOptimization
