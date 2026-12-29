import Conjectures.Goldbach.LocalFourierLaplaceOptima
/- This adapts the local SignedWindowOptimization and FourierLaplaceOptima
   threshold proofs. Keep both extrema and identify the dual minimizer. -/
namespace WindowAudit
open LocalGoldbach.SignedWindowOptimization MeasureTheory Set intervalIntegral
noncomputable section
set_option maxHeartbeats 1200000

def error (l r : ℝ) (k : ℝ → ℝ) (c : ℝ) := ∫ x in l..r, |1-c*k x|
def Exact (l r : ℝ) (k : ℝ → ℝ) (c m : ℝ) : Prop :=
  IsGreatest (retainedMass l r k) m ∧ error l r k c = m ∧
    IsLeast (Set.range (error l r k)) m

theorem greatest_at_threshold {l b r c σ : ℝ} {k : ℝ → ℝ}
    (hl : l ≤ b) (hr : b ≤ r) (hσ : |σ|=1) (hk : Continuous k)
    (hbalance : (∫ x in l..b, k x)=(∫ x in b..r, k x))
    (hleft : ∀ x ∈ Icc l b, σ*(1-c*k x) ≤ 0)
    (hright : ∀ x ∈ Icc b r, 0 ≤ σ*(1-c*k x)) :
    Exact l r k c (σ*(l+r-2*b)) := by
  have hpr : IsGreatest (retainedMass l r k) (σ*(l+r-2*b)) := by
    constructor
    · have hi := threshold_integral (σ := σ) hl hr
      have hw := threshold_weighted_integral (σ := σ) hl hr k hk
      refine ⟨thresholdWeight b σ, hi.1, ?_, ?_, hi.2⟩
      · intro x _
        unfold thresholdWeight
        split <;> simp [hσ]
      · rw [hw.2, hbalance]
        ring
    · intro m hm
      obtain ⟨g, hg, hcap, hz, rfl⟩ := hm
      exact threshold_optimal hl hr hσ hg hk hcap hz hbalance hleft hright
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

  have heq : error l r k c = σ*(l+r-2*b) := by
    change (∫ x in l..r, |D x|) = _
    rw [← integral_add_adjacent_intervals (hD.abs.intervalIntegrable l b) (hD.abs.intervalIntegrable b r),
      he₁, he₂, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hDint, hDint, hbalance]
    ring
  refine ⟨hpr,heq,⟨c,heq⟩,?_⟩
  rintro _ ⟨z,rfl⟩
  obtain ⟨g, i, cap, zero, h⟩ := hpr.1
  have d := boxed_window_dual (c := z) (hl.trans hr) i hk cap
  rw [zero,mul_zero,zero_add,h] at d
  exact d

private theorem greatest_decreasing {l b r : ℝ} {k : ℝ → ℝ}
    (hl : l ≤ b) (hr : b ≤ r) (hk : Continuous k) (hkb : 0 < k b)
    (hbalance : (∫ x in l..b, k x)=(∫ x in b..r, k x))
    (hleft : ∀ x ∈ Icc l b, k b ≤ k x)
    (hright : ∀ x ∈ Icc b r, k x ≤ k b) :
    Exact l r k (k b)⁻¹ (l+r-2*b) := by
  convert greatest_at_threshold (c := (k b)⁻¹) (σ := 1) hl hr (by norm_num) hk hbalance ?_ ?_
    using 1
  · ring
  · intro x hx
    rw [one_mul, ← div_eq_inv_mul]
    exact sub_nonpos.mpr ((le_div_iff₀ hkb).mpr (by simpa using hleft x hx))
  · intro x hx
    rw [one_mul, ← div_eq_inv_mul]
    exact sub_nonneg.mpr ((div_le_one hkb).mpr (hright x hx))

private theorem greatest_increasing {l b r : ℝ} {k : ℝ → ℝ}
    (hl : l ≤ b) (hr : b ≤ r) (hk : Continuous k) (hkb : 0 < k b)
    (hbalance : (∫ x in l..b, k x)=(∫ x in b..r, k x))
    (hleft : ∀ x ∈ Icc l b, k x ≤ k b)
    (hright : ∀ x ∈ Icc b r, k b ≤ k x) :
    Exact l r k (k b)⁻¹ (2*b-l-r) := by
  convert greatest_at_threshold (c := (k b)⁻¹) (σ := -1) hl hr (by norm_num) hk hbalance ?_ ?_
    using 1
  · ring
  · intro x hx
    rw [← div_eq_inv_mul]
    linarith [(div_le_one hkb).mpr (hleft x hx)]
  · intro x hx
    rw [← div_eq_inv_mul]
    have h := (le_div_iff₀ hkb).mpr (by simpa using hright x hx : (1:ℝ)*k b ≤ k x)
    linarith

private theorem integral_cos_scaled {A l r : ℝ} (hA : A ≠ 0) :
    (∫ x in l..r, Real.cos (A*x)) = (Real.sin (A*r)-Real.sin (A*l))/A := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos hA, integral_cos, smul_eq_mul]
  ring

private theorem integral_cosh_scaled {A l r : ℝ} (hA : A ≠ 0) :
    (∫ x in l..r, Real.cosh (A*x)) = (Real.sinh (A*r)-Real.sinh (A*l))/A := by
  have h (a b : ℝ) : (∫ x in a..b, Real.cosh x) = Real.sinh b-Real.sinh a := by
    exact intervalIntegral.integral_deriv_eq_sub' Real.sinh Real.deriv_sinh
      (fun _ _ => Real.differentiableAt_sinh) Real.continuous_cosh.continuousOn
  rw [intervalIntegral.integral_comp_mul_left Real.cosh hA, h, smul_eq_mul]
  ring

private theorem integral_exp_scaled {A l r : ℝ} (hA : A ≠ 0) :
    (∫ x in l..r, Real.exp (A*x)) = (Real.exp (A*r)-Real.exp (A*l))/A := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hA, integral_exp, smul_eq_mul]
  ring

/-- Fourier notch on [0,1], the normalized half-window for an even profile. -/
theorem cosine {A : ℝ} (hA : 0 < A) (hA' : A ≤ Real.pi) :
    Exact 0 1 (fun x => Real.cos (A*x)) (Real.cos (A*(Real.arcsin (Real.sin A/2)/A)))⁻¹
      (1-2*(Real.arcsin (Real.sin A/2)/A)) := by
  let b := Real.arcsin (Real.sin A/2)/A
  have hs : 0 ≤ Real.sin A := Real.sin_nonneg_of_mem_Icc ⟨hA.le,hA'⟩
  have hb₀ : 0 ≤ b := div_nonneg (Real.arcsin_nonneg.mpr (by positivity)) hA.le
  have hc : Real.arcsin (Real.sin A/2) < Real.pi/2 :=
    Real.arcsin_lt_pi_div_two.mpr (by linarith [Real.sin_le_one A])
  have hb₁ : b ≤ 1 := (div_le_iff₀ hA).mpr (by
    rw [one_mul]
    rcases le_total A (Real.pi/2) with v|v
    · exact (Real.arcsin_le_arcsin (by linarith : Real.sin A/2 ≤ Real.sin A)).trans
        (Real.arcsin_sin (by linarith [Real.pi_pos]) v).le
    · linarith)
  have hbA : A*b < Real.pi/2 := by
    rw [show A*b = Real.arcsin (Real.sin A/2) by dsimp [b]; field_simp]
    exact hc
  have hroot : Real.sin (A*b) = Real.sin A/2 := by
    rw [show A*b = Real.arcsin (Real.sin A/2) by dsimp [b]; field_simp]
    exact Real.sin_arcsin (by linarith) (by linarith [Real.sin_le_one A])
  simpa only [zero_add] using greatest_decreasing (k := fun x => Real.cos (A*x))
    hb₀ hb₁ (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hA.le hb₀, Real.pi_pos], hbA⟩)
    (by rw [integral_cos_scaled hA.ne', integral_cos_scaled hA.ne', mul_zero, mul_one,
      Real.sin_zero, hroot]; ring)
    (fun x hx => Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hA.le hx.1)
      (by linarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left hx.2 hA.le))
    (fun x hx => Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hA.le hb₀)
      (by have h := mul_le_mul_of_nonneg_left hx.2 hA.le; linarith [Real.pi_pos])
      (mul_le_mul_of_nonneg_left hx.1 hA.le))

/-- Symmetric Laplace notch on the normalized half-window. -/
theorem symmetric {A : ℝ} (hA : 0 < A) :
    Exact 0 1 (fun x => Real.cosh (A*x)) (Real.cosh (A*(Real.arsinh (Real.sinh A/2)/A)))⁻¹
      (2*(Real.arsinh (Real.sinh A/2)/A)-1) := by
  let b := Real.arsinh (Real.sinh A/2)/A
  have hs : 0 ≤ Real.sinh A := by simpa using Real.sinh_le_sinh.mpr hA.le
  have hb₀ : 0 ≤ b := div_nonneg (Real.arsinh_nonneg_iff.mpr (by positivity)) hA.le
  have hb₁ : b ≤ 1 := (div_le_iff₀ hA).mpr (by
    rw [one_mul]
    calc
      _ ≤ Real.arsinh (Real.sinh A) := Real.arsinh_le_arsinh.mpr (by linarith)
      _ = A := Real.arsinh_sinh A)
  have hroot : Real.sinh (A*b) = Real.sinh A/2 := by
    rw [show A*b = Real.arsinh (Real.sinh A/2) by dsimp [b]; field_simp, Real.sinh_arsinh]
  have hm {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Real.cosh (A*x) ≤ Real.cosh (A*y) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity),
      abs_of_nonneg (mul_nonneg hA.le (hx.trans hxy))]
    exact mul_le_mul_of_nonneg_left hxy hA.le
  simpa only [sub_zero] using greatest_increasing (k := fun x => Real.cosh (A*x))
    hb₀ hb₁ (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (Real.cosh_pos _)
    (by rw [integral_cosh_scaled hA.ne', integral_cosh_scaled hA.ne', mul_zero, mul_one,
      Real.sinh_zero, hroot]; ring)
    (fun _ hx => hm hx.1 hx.2) (fun _ hx => hm hb₀ hx.1)

/-- Cancelling one real Laplace frequency on the full normalized interval. -/
theorem oneSided {A : ℝ} (hA : 0 < A) :
    Exact (-1) 1 (fun x => Real.exp (A*x)) (Real.exp (A*(Real.log (Real.cosh A)/A)))⁻¹
      (2*(Real.log (Real.cosh A)/A)) := by
  let b := Real.log (Real.cosh A)/A
  have hc : 0 < Real.cosh A := Real.cosh_pos _
  have he : Real.exp (-A) ≤ Real.exp A := Real.exp_le_exp.mpr (by linarith)
  have hleft : Real.exp (-A) ≤ Real.cosh A := by rw [Real.cosh_eq]; linarith
  have hright : Real.cosh A ≤ Real.exp A := by rw [Real.cosh_eq]; linarith
  have hb₀ : -1 ≤ b := (le_div_iff₀ hA).mpr (by
    simpa using Real.log_le_log (Real.exp_pos _) hleft)
  have hb₁ : b ≤ 1 := (div_le_iff₀ hA).mpr (by
    simpa using Real.log_le_log hc hright)
  have hroot : Real.exp (A*b) = Real.cosh A := by
    rw [show A*b = Real.log (Real.cosh A) by dsimp [b]; field_simp, Real.exp_log hc]
  have hm {x y : ℝ} (hxy : x ≤ y) : Real.exp (A*x) ≤ Real.exp (A*y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hA.le)
  convert greatest_increasing (k := fun x => Real.exp (A*x))
    hb₀ hb₁ (Real.continuous_exp.comp (continuous_const.mul continuous_id)) (Real.exp_pos _)
    (by rw [integral_exp_scaled hA.ne', integral_exp_scaled hA.ne', hroot, Real.cosh_eq,
      mul_one, mul_neg, mul_one]; ring)
    (fun _ hx => hm hx.2) (fun _ hx => hm hx.1) using 1
  ring


#print axioms cosine
#print axioms symmetric
#print axioms oneSided
end
end WindowAudit
