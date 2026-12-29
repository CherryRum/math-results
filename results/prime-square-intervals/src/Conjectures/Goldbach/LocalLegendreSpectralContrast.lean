import Conjectures.Goldbach.LocalLegendreSpectralTest
import Conjectures.Goldbach.LocalLegendreSpectralPower

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

def emptyRow (n : ℕ) := ¬∃ p : ℕ, p.Prime ∧ n^2<p ∧ p<(n+1)^2

theorem zero_part {n : ℕ} (hn : 1<(n:ℝ)) (h : emptyRow n) {u : ℝ} (hu : u ∈ domain n) :
    thetaPart n u = 0 := by
  obtain ⟨lo,hi,_⟩ := position_bounds hn hu
  have np := zero_lt_one.trans hn
  apply le_antisymm _ (theta_nonnegative hn hu)
  apply sub_nonpos.mpr
  by_contra! ht
  obtain ⟨p,prime,l,r⟩ := prime_of_increase (sq_pos_of_pos np) lo ht
  have high : p ≤ n^2+2*n := by exact_mod_cast r.trans hi
  exact h ⟨p,prime,by exact_mod_cast l,by nlinarith⟩

theorem empty_line {e : ℝ} (he : 0<e) (he' : e≤1/100) :
    ∃ A : ℝ, 0<A ∧ ∀ᶠ n : ℕ in atTop, emptyRow n → ∀ u ∈ domain n,
      (log n)^2*‖poly n e u-(u:ℂ)‖ ≤ A := by
  obtain ⟨A,hA,H⟩ := profile he he'
  refine ⟨A,hA,?_⟩
  filter_upwards [H,eventually_gt_atTop (1:ℕ)] with n h hn
  intro hem u hu
  have hh := h u hu
  rw [zero_part (by exact_mod_cast hn) hem hu,zero_div,Complex.ofReal_zero,sub_zero,
    norm_sub_rev] at hh
  exact hh

private theorem typical_position {N i : ℕ} {γ : ℝ} (hn : 1<(N:ℝ))
    (hs : 4*(log N)^2 ≤ (N:ℝ)) (hi : i<N) (hg : 0≤γ) (ok : i ∉ overloaded N 2 γ)
    {u : ℝ} (hu : u ∈ domain (N+i)) :
    (log N)^2*|u-thetaPart (N+i) u/((N+i:ℕ):ℝ)| ≤ 2 := by
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  let n := N+i
  have hN : (N:ℝ) ≤ n := by exact_mod_cast Nat.le_add_right N i
  have nn := hn.trans_le hN
  have nn0 := zero_lt_one.trans nn
  obtain ⟨lo,up,err⟩ := position_bounds nn hu
  have hd : discrepancy ((n:ℝ)^2) (position n u) ≤ N/(log N)^2 := by
    apply le_of_not_gt
    intro hbad
    apply ok
    refine mem_filter.mpr ⟨mem_range.mpr hi,1,fun _ => (n:ℝ)^2,
      fun _ => position n u,?_,?_,?_⟩
    · simpa using Real.one_le_rpow hn.le hg
    · constructor
      · intro j _
        refine ⟨by simp [edge,n],lo,up.trans ?_⟩
        unfold edge
        dsimp only [n]
        push_cast
        linarith
      · intro j hj
        omega
    · simpa using hbad
  change (log N)^2*|u-thetaPart n u/(n:ℝ)| ≤ 2
  rw [←mul_div_cancel_right₀ u nn0.ne',←sub_div,abs_div,abs_of_pos nn0,←mul_div_assoc,
    div_le_iff₀ nn0]
  unfold discrepancy at hd
  have hh := (le_div_iff₀ (pow_pos lp 2)).mp hd
  rw [mul_div_cancel_right₀ u nn0.ne']
  unfold thetaPart
  rw [mul_comm,←abs_of_pos (pow_pos lp 2),←abs_mul,abs_le]
  have a := (abs_le.mp err)
  have b := abs_le.mp (show |(Chebyshev.theta (position n u)-Chebyshev.theta ((n:ℝ)^2)-
      (position n u-(n:ℝ)^2))*(log N)^2| ≤ N by rw [abs_mul,abs_of_pos (pow_pos lp 2)]; exact hh)
  constructor <;> linarith only [b.1,b.2,hs,hN,
    mul_le_mul_of_nonneg_right a.1 (sq_nonneg (log N)),
    mul_le_mul_of_nonneg_right a.2 (sq_nonneg (log N))]

/-- Except for at most N^(5/6+ε) rows the entire complex trajectory stays near zero. -/
theorem flat_rows {e ε : ℝ} (he : 0<e) (he' : e≤1/100) (ep : 0<ε) :
    ∃ A : ℝ, 0<A ∧ ∀ᶠ N : ℕ in atTop,
      (((range N).filter fun i => ∃ u ∈ domain (N+i),
        A < (log N)^2*‖poly (N+i) e u‖).card:ℝ) ≤ (N:ℝ)^(5/6+ε) := by
  let d := min (1/100:ℝ) (ε/5)
  have dp : 0<d := by unfold d; positivity
  have du : d ≤ 1/100 := min_le_left ..
  have dε : 5*d ≤ ε := by linarith [show d ≤ ε/5 from min_le_right ..]
  obtain ⟨C,hC,H⟩ := profile he he'
  obtain ⟨n₀,h⟩ := eventually_atTop.mp H
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [power_packing dp du 2,eventually_ge_atTop n₀,eventually_gt_atTop (1:ℕ),
    gn.eventually (swallow 2 (C:=4) (r:=1) (by norm_num) (by norm_num))]
    with N hp hn₀ hn hs
  have h1 : 1<(N:ℝ) := by exact_mod_cast hn
  have lp := Real.log_pos h1
  apply le_trans _ (hp.trans (Real.rpow_le_rpow_of_exponent_le h1.le
    (show 5/6+5*d ≤ 5/6+ε by linarith)))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,u,hu,hbad⟩ := mem_filter.mp hi
  by_contra ok
  have hh := typical_position h1 (by simpa using hs) (mem_range.mp hi) (by positivity) ok hu
  have hc := h (N+i) (by omega) u hu
  let z := (u:ℂ)-↑(thetaPart (N+i) u/((N+i:ℕ):ℝ))
  have hl : (log N)^2 ≤ (log ((N+i:ℕ):ℝ))^2 := pow_le_pow_left₀ lp.le
    (Real.log_le_log (zero_lt_one.trans h1) (by exact_mod_cast Nat.le_add_right N i)) _
  rw [sub_right_comm] at hc
  have heq : (log N)^2*‖z-poly (N+i) e u‖ ≤ C :=
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans hc
  have hz : (log N)^2*‖z‖ ≤ 2 := by
    unfold z
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hh
  have hr := norm_sub_le z (z-poly (N+i) e u)
  rw [sub_sub_cancel] at hr
  linarith only [hbad,heq,hz,mul_le_mul_of_nonneg_left hr (sq_nonneg (log N))]

#print axioms flat_rows
#print axioms empty_line

end LocalLegendre.Spectral
