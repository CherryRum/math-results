import Conjectures.Goldbach.LocalLegendreSpectralBulk

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

def energyCost (N e : ℝ) (k : ℕ) (x : ℝ) :=
  N^2*((log N)^k)^2 * (∫ t in (0:ℝ)..shift (N^2) x, ‖bulk N e t‖^2)
    + (log N)^k*pp x

private theorem cost_diff (N e x y : ℝ) (k : ℕ) :
    energyCost N e k y - energyCost N e k x =
      N^2*((log N)^k)^2 * (∫ t in shift (N^2) x..shift (N^2) y, ‖bulk N e t‖^2)
        + (log N)^k*(pp y-pp x) := by
  have hc : Continuous (fun t => ‖bulk N e t‖^2) := (bulk_cont N e).norm.pow 2
  have hh := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 0 (shift (N^2) x)) (hc.intervalIntegrable _ (shift (N^2) y))
  rw [energyCost,energyCost,←hh]
  ring

theorem cost_mono {N x y : ℝ} (hn : 1<N) (hx : 0<x) (h : x≤y) (e : ℝ) (k : ℕ) :
    energyCost N e k x ≤ energyCost N e k y := by
  rw [←sub_nonneg,cost_diff]
  have hs : shift (N^2) x ≤ shift (N^2) y :=
    sub_le_sub (Real.log_le_log hx h) le_rfl
  exact add_nonneg (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hs
    (fun t _ => sq_nonneg _))) (mul_nonneg (pow_nonneg (log_pos hn).le _)
      (sub_nonneg.mpr (pp_mono h)))

private theorem upper_shift {X y : ℝ} (hp : 0<X) (hy : 0<y) (h : y≤4*X) :
    shift X y ≤ 2 := by
  have ht := Real.log_le_log hy h
  rw [Real.log_mul (by norm_num) hp.ne',show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at ht
  norm_num at ht
  unfold shift
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private theorem shift_diff {X x y : ℝ} (hp : 0<X) (hx : X≤x) (h : x≤y) :
    X*(shift X y-shift X x) ≤ y-x := by
  have xp := hp.trans_le hx
  have yp := xp.trans_le h
  have h0 := sub_nonneg.mpr (Real.log_le_log xp h)
  unfold shift
  rw [sub_sub_sub_cancel_right]
  apply (mul_le_mul_of_nonneg_right hx h0).trans
  rw [←Real.log_div yp.ne' xp.ne']
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos yp xp)) xp.le).trans_eq
  field_simp

theorem budget_by_cost {e : ℝ} (he : 0<e) (he' : e ≤ 1/100) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ x y : ℝ, N^2 ≤ x → x ≤ y → y ≤ 4*N^2 →
      (log N)^k*(budget (N^2) (N^(1+e)) y - budget (N^2) (N^(1+e)) x) ≤
      2*(y-x)+energyCost N e k y-energyCost N e k x := by
  filter_upwards [signal_majorant he he' k,eventually_gt_atTop (1:ℝ)] with N H hn
  intro x y hx h h1
  let X := N^2
  let T := N^(1+e)
  let B := (log N)^k
  let a := shift X x
  let b := shift X y
  have np := zero_lt_one.trans hn
  have xp : 0<X := by unfold X; positivity
  have x0 := xp.trans_le hx
  have hab : a≤b := sub_le_sub (Real.log_le_log x0 h) le_rfl
  have ha : 0≤a := sub_nonneg.mpr (Real.log_le_log xp hx)
  have hb : b≤2 := upper_shift xp (x0.trans_le h) h1
  have hc := (signal_cont X T).norm
  have hd : Continuous (fun t => ‖bulk N e t‖^2) := (bulk_cont N e).norm.pow 2
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hab
    ((hc.intervalIntegrable _ _).const_mul B)
    (intervalIntegrable_const (c:=(2:ℝ)) |>.add
      ((hd.intervalIntegrable _ _).const_mul (B^2)))
    (fun t ht => H t ⟨ha.trans ht.1,ht.2.trans hb⟩)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const
      ((hd.intervalIntegrable _ _).const_mul (B^2)),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at hh
  have eq := intervalIntegral.integral_add_adjacent_intervals
    (μ:=volume) (hc.intervalIntegrable 0 a) (hc.intervalIntegrable _ b)
  rw [add_sub_assoc,cost_diff,budget,budget,←eq]
  change B*(X*(_ + _) + _ - (X*_ + _)) ≤ 2*(y-x)+(X*B^2*_+B*_)
  have len : X*(b-a) ≤ y-x := shift_diff xp hx h
  linarith only [len,mul_le_mul_of_nonneg_left hh xp.le]


theorem cost_total {e : ℝ} (he : 0<e) (he' : e ≤ 1/100) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, energyCost N e k (4*N^2)-energyCost N e k (N^2)
      ≤ N*N^(5/6+5*e) := by
  obtain ⟨C,hC,H⟩ := bulk_energy he he'
  have h4 : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
  let D := (log 4 + 4)*6
  have hD : 0<D := by unfold D; positivity
  filter_upwards [H,swallow (k*2+24) (C:=2*C) (by positivity) he,
    swallow k (C:=2*D) (by positivity) he,eventually_gt_atTop (1:ℝ)] with N hb hs hw hn
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  have xp : 0<N^2 := by positivity
  let y := 4*N^2
  have yp : 0<y := by unfold y; positivity
  have hy : N^2≤y := by dsimp [y]; linarith
  have len : 0≤shift (N^2) y := sub_nonneg.mpr (Real.log_le_log xp hy)
  have hc : Continuous (fun t => ‖bulk N e t‖^2) := (bulk_cont N e).norm.pow 2
  have hi := intervalIntegral.integral_mono_interval (μ:=volume)
    (f:=fun t => ‖bulk N e t‖^2) (le_refl (0:ℝ)) len (upper_shift xp yp le_rfl)
    (ae_of_all _ (fun t => sq_nonneg _)) (hc.intervalIntegrable ..)
  have hE : 2*(N^2*((log N)^k)^2 * (∫ t in (0:ℝ)..shift (N^2) y, ‖bulk N e t‖^2)) ≤
      N*N^(5/6+5*e) := by
    have heq : N^2*N^e*N^(-gain e) = N*N^(5/6+5*e) := by
      rw [←Real.rpow_two,←Real.rpow_add np,←Real.rpow_add np,
        show (2:ℝ)+e+ -gain e = 1+(5/6+5*e) by unfold gain; ring,
        Real.rpow_add np,Real.rpow_one]
    rw [pow_add,pow_mul] at hs
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hi.trans hb)
      (by positivity : 0≤ N^2*((log N)^k)^2)) (by norm_num : (0:ℝ)≤2)).trans
    rw [←heq]
    linarith only [mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ N^2*N^(-gain e))]
  have hp : pp y-pp (N^2) ≤ D*N := by
    have h := abs_psi_sub_theta_le_mul_sqrt y
    have hy' : √y = 2*N := by
      unfold y
      rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq np.le]
      norm_num
    rw [hy'] at h
    unfold pp D
    linarith only [(abs_le.mp h).2,Chebyshev.theta_le_psi (N^2)]
  have hp' : 2*((log N)^k * (pp y-pp (N^2))) ≤ N*N^(5/6+5*e) := by
    have hle := Real.rpow_le_rpow_of_exponent_le hn.le (show e ≤ 5/6+5*e by linarith)
    linarith only [mul_le_mul_of_nonneg_left hp (pow_nonneg lp.le k),
      mul_le_mul_of_nonneg_left (hw.trans hle) np.le]
  rw [cost_diff,show shift (N^2) (N^2) = 0 by rw [shift,sub_self]]
  dsimp only [y] at hE hp'
  linarith only [hE,hp']

#print axioms cost_total

end LocalLegendre.Spectral
