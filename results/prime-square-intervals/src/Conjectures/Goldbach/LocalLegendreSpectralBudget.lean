import Conjectures.Goldbach.LocalLegendreSpectralVariation

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

theorem swallow (k : ℕ) {C r : ℝ} (hc : 0<C) (hr : 0<r) :
    ∀ᶠ X : ℝ in atTop, C*(log X)^k ≤ X^r := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop (k:ℝ) hr).bound
    (by positivity : (0:ℝ)<1/C)),eventually_gt_atTop (1:ℝ)] with X h hx
  have h0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [Real.rpow_natCast,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  exact (mul_le_mul_of_nonneg_left h hc.le).trans_eq (by field_simp)

theorem budget_bound {τ : ℝ} (hτ : 0<τ) (hu : τ<5/12) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      (log X)^k * (budget X (height τ X) (4*X) - budget X (height τ X) X) ≤ 2*X := by
  filter_upwards [signal_saving hτ hu k,eventually_ge_atTop (4:ℝ),
    swallow (k+1) (C:=8) (r:=1/2) (by norm_num) (by norm_num)] with X h hx hs
  let T := height τ X
  have hx0 : 0<X := by linarith
  have hl : 0 ≤ log X := Real.log_nonneg (by linarith)
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have he : shift X (4*X) = log 4 := by
    rw [shift,Real.log_mul (by norm_num) hx0.ne',add_sub_cancel_right]
  have hi := intervalIntegral.integral_mono_interval (μ:=volume) (f:=fun t => ‖signal X T t‖)
    (le_refl (0:ℝ)) (Real.log_nonneg (by norm_num : (1:ℝ)≤4)) h4
    (ae_of_all _ (fun t => norm_nonneg _)) ((signal_cont X T).norm.intervalIntegrable ..)
  have hm := (mul_le_mul_of_nonneg_left hi (pow_nonneg hl k)).trans h
  have hp : (log X)^k * pp (4*X) ≤ X := by
    have hb := Chebyshev.psi_sub_theta_le (show 1 ≤ 4*X by linarith)
    have hu : log (4*X) ≤ 2*log X := by
      rw [Real.log_mul (by norm_num) hx0.ne']
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<4) hx]
    have heq : √(4*X) = 2*√X := by rw [Real.sqrt_mul (by norm_num)]; norm_num
    rw [heq] at hb
    apply (mul_le_mul_of_nonneg_left (hb.trans
      (mul_le_mul_of_nonneg_left hu (by positivity))) (pow_nonneg hl k)).trans
    rw [←Real.sqrt_eq_rpow,pow_succ] at hs
    nlinarith only [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg X), Real.sq_sqrt hx0.le]
  have h0 : 0 ≤ (log X)^k * pp X :=
    mul_nonneg (pow_nonneg hl k) (sub_nonneg.mpr (Chebyshev.theta_le_psi X))
  have eq : shift X X = 0 := sub_self _
  change (log X)^k * (budget X T (4*X)-budget X T X) ≤ _
  rw [budget,budget,he,eq,intervalIntegral.integral_same]
  linarith only [hp,h0,mul_le_mul_of_nonneg_left hm hx0.le]

theorem remainder_bound {τ α : ℝ} (hτ : 0<τ) (hu : τ<5/12) (ha : α < 2*τ) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ x ∈ Set.Icc X (4*X),
      (log X)^k * X^α * ‖remZ X (height τ X) x‖ ≤ X := by
  obtain ⟨C,hC,H⟩ := explicit_formula_psi
  filter_upwards [swallow (k+2) (C:=18*C) (r:=2*τ-α) (by positivity) (by linarith),
    eventually_ge_atTop (4:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by positivity : 0<2*τ)).eventually_ge_atTop 2]
    with X hs hx hl ht
  intro x h
  obtain ⟨h1,h2⟩ := h
  let T := height τ X
  have hx0 : 0<X := by linarith
  have hlp : 0<log X := by linarith
  have he : T = X^(2*τ) := height_eq τ hx0
  have ht2 : 2 ≤ T := he.symm ▸ ht
  have ht0 : 0<T := by linarith
  have htX : T ≤ X := by
    rw [he]
    exact Real.rpow_le_self_of_one_le (by linarith) (by linarith)
  have hx' : 2 ≤ x := by linarith
  have hlog : log x ≤ 2*log X := by
    apply (Real.log_le_log (by linarith : 0<x) h2).trans
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<4) hx]
  have hb : x*(log x)^2/T + log x ≤ 18*X*(log X)^2/T := by
    have hh := div_le_div_of_nonneg_right (mul_le_mul h2
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2)
      (sq_nonneg _) (by positivity)) ht0.le
    have hw : log X ≤ X*(log X)^2/T := by
      apply (le_div_iff₀ ht0).mpr
      nlinarith only [mul_le_mul_of_nonneg_left htX hlp.le,
        mul_le_mul_of_nonneg_left (show log X ≤ (log X)^2 by nlinarith) hx0.le]
    simp only [div_eq_mul_inv] at hh hw ⊢
    linarith only [hh,hw,hlog]
  rw [remZ,primitive_eq hx0 (by linarith : 0<x)]
  apply (mul_le_mul_of_nonneg_left ((H x T hx' ht2 (htX.trans h1)).trans
    (mul_le_mul_of_nonneg_left hb hC.le)) (by positivity : 0 ≤ (log X)^k*X^α)).trans
  have hsave : 18*C*(log X)^(k+2)*X^α ≤ T := by
    apply (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hx0.le α)).trans_eq
    rw [←Real.rpow_add hx0,sub_add_cancel,he]
  rw [pow_add] at hsave
  field_simp
  linarith only [hsave]

end LocalLegendre.Spectral
