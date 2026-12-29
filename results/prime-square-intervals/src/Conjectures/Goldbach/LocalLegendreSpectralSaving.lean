import Conjectures.Goldbach.LocalLegendreSpectralKernel

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

/-- At any fixed exponent below 5/12 the zero mass beats every log power. -/
theorem mass_saving {τ : ℝ} (hτ : 0<τ) (hu : τ<5/12) (k : ℕ) :
    ∀ᶠ D : ℝ in atTop,
      (log D)^k * (∑ z ∈ nontrivialZerosUpTo (D^τ),
        (zeroMultiplicity z:ℝ)*D^(z.re-1)) ≤ 1 := by
  obtain ⟨d,hd,hgap⟩ := vinogradovKorobov_box_gap vinogradovKorobov_zero_gap
  obtain ⟨A,hA,hzero⟩ := huxley_zero_sum_margin
  let r := 1-12/5*τ
  have hr : 0<r := by unfold r; linarith
  have hs := Real.tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop (2+1/3) (by norm_num : (0:ℝ)<1/3)).bound hr)
  filter_upwards [hgap,huxley_interval_parameters (a:=2) (by norm_num) hd,hs,
    eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop hτ).eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop A,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (((k:ℝ)+49)/d)] with D hg hp hsmall hD hT hA' hlarge
  let L := log D
  let l := log L
  let F := huxleyIntervalCorrection 2 D
  let V := vinogradovKorobovDenom D
  change 16≤L ∧ 1≤l ∧ 0<V ∧ F=V*l^(2:ℝ) ∧ _ at hp
  obtain ⟨hL,hl,hV,hFE,_⟩ := hp
  have hLp : 0<L := by linarith
  have hlp : 0<l := by linarith
  have hD0 : 0<D := by linarith
  have hF : 0 ≤ F := by rw [hFE]; positivity
  have hf : F ≤ r*L := by
    change ‖l^(2+1/3:ℝ)‖ ≤ r*‖L^(1/3:ℝ)‖ at hsmall
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlp.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hLp.le _)] at hsmall
    apply (mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hLp.le (2/3:ℝ))).trans_eq
    rw [mul_left_comm,←Real.rpow_add hLp]
    norm_num
  have hmargin : (12/5)*log (D^τ)+F ≤ log D := by
    rw [Real.log_rpow hD0]
    dsimp only [r,L] at hf
    linarith
  have hδ (z : ℂ) (hz : z∈nontrivialZerosUpTo (D^τ)) : d/V≤1-z.re := by
    apply (div_le_iff₀ hV).mpr
    obtain ⟨h₀,h₁,h₂,h₃⟩ := mem_nontrivialZerosUpTo.mp hz
    have ht : D^τ ≤ D := Real.rpow_le_self_of_one_le hD.le (by linarith)
    exact hg z (mem_nontrivialZerosUpTo.mpr ⟨h₀,h₁,h₂,h₃.trans ht⟩)
  have hsum := hzero hD hT hF hmargin hδ
  have he : -F*(d/V) = -(d*l^2) := by rw [hFE,Real.rpow_two]; field_simp
  rw [he,Real.exp_neg] at hsum
  apply (mul_le_mul_of_nonneg_left hsum (pow_nonneg hLp.le k)).trans
  rw [←mul_assoc,←div_eq_mul_inv,div_le_one (by positivity)]
  change L^k * (A*(1+L)^24) ≤ _
  have hlogL : log (1+L) ≤ 2*l := by
    have hh := Real.log_le_log (by linarith : 0<1+L) (by linarith : 1+L≤2*L)
    rw [Real.log_mul (by norm_num) hLp.ne'] at hh
    change log (1+L) ≤ log 2 + l at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  change ((k:ℝ)+49)/d ≤ l at hlarge
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hlarge) hlp.le
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul hA.ne' (by positivity),Real.log_pow,Real.log_exp]
  have hA'' : log A ≤ l := Real.log_le_log hA hA'
  change (k:ℝ)*l+(log A+↑(24:ℕ)*log (1+L)) ≤ _
  norm_num
  nlinarith only [hA'',hb,hlogL]


def height (τ X : ℝ) := (X^2)^τ

theorem height_eq (τ : ℝ) {X : ℝ} (hX : 0 < X) :
    height τ X = X^(2*τ) := by
  unfold height
  rw [←Real.rpow_natCast_mul hX.le]
  norm_num

theorem signal_saving {τ : ℝ} (hτ : 0<τ) (hu : τ<5/12) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, (log X)^k *
      (∫ t in (0:ℝ)..2, ‖signal X (height τ X) t‖) ≤ 1 := by
  obtain ⟨K,hK,HK⟩ := signal_energy
  filter_upwards [(tendsto_pow_atTop (by decide : 2≠(0:ℕ))).eventually
    (mass_saving hτ hu (k*2+2)),eventually_ge_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2*K),
    (tendsto_rpow_atTop (by positivity : 0<2*τ)).eventually_ge_atTop 2]
    with X hm hx hl ht
  let T := height τ X
  let L := log (X^2)
  let B := (log X)^k
  have hx0 : 0<X := by linarith
  have hlp : 0<log X := by linarith
  have he : L = 2*log X := by unfold L; rw [Real.log_pow]; norm_num
  have hL : 0<L := by linarith
  have ht2 : 2 ≤ T := by rw [show T = X^(2*τ) from height_eq τ hx0]; exact ht
  have htX : T ≤ X := by
    rw [show T = X^(2*τ) from height_eq τ hx0]
    exact Real.rpow_le_self_of_one_le (by linarith) (by linarith)
  have hlog : log (T+2) ≤ L := Real.log_le_log (by linarith) (by nlinarith)
  have hlog0 : 0 ≤ log (T+2) := Real.log_nonneg (by linarith)
  have hscale : 2*B^2 * (K*log (T+2)) ≤ L^(k*2+2) := by
    rw [pow_add,pow_mul]
    calc
      _ = B^2 * ((2*K)*log (T+2)) := by ring
      _ ≤ (L^k)^2 * (L*L) := by
        unfold B
        gcongr <;> linarith
      _ = _ := by ring
  have he2 : 2*B^2 * (∫ t in (0:ℝ)..2, ‖signal X T t‖^2) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (HK hx0 ht2) (by positivity : 0 ≤ 2*B^2)).trans
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hscale (by positivity)).trans hm
  have hc := (signal_cont X T).norm
  have h := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=2) (by norm_num)
    ((hc.intervalIntegrable _ _).const_mul B)
    (intervalIntegrable_const (c:=(1:ℝ)/4) |>.add
      (((hc.pow 2).intervalIntegrable _ _).const_mul (B^2)))
    (fun t _ => by
      change B*‖signal X T t‖ ≤ 1/4+B^2*‖signal X T t‖^2
      nlinarith only [sq_nonneg (B*‖signal X T t‖-1/2)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const
      (((hc.pow 2).intervalIntegrable _ _).const_mul (B^2)),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at h
  apply h.trans
  simp only [Pi.pow_apply]
  linarith only [he2]

end LocalLegendre.Spectral
