import Conjectures.Goldbach.LocalLegendreFermatAdaptive
import Conjectures.Goldbach.LocalLegendreMovingBlocks

namespace LocalLegendre.FermatAdaptive
open Finset Filter Real MovingBlocks DivisorReadout LocalGoldbach.SquareRichIntervals

def index (n : ℕ) := Nat.log 16 n
noncomputable def chosen (k n : ℕ) := certified n (gain k*n.sqrt) ((gain k)^2) (wheel k)

private theorem index_lim : Tendsto index atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (16^k)] with n lo
  have nz : n≠0 := (lt_of_lt_of_le (by positivity : 0<16^k) lo).ne'
  exact (Nat.le_log_iff_pow_le (by decide) nz).mpr lo

private theorem windows (n : ℕ) : (window n).filter Nat.Prime=primes n := by
  ext p
  rw [mem_filter,mem_primes,window,mem_Ioc]
  constructor
  · rintro ⟨⟨a,b⟩,pr⟩; exact ⟨pr,a,by nlinarith only [b]⟩
  · rintro ⟨pr,a,b⟩; exact ⟨⟨a,by nlinarith only [b]⟩,pr⟩

theorem single_row {N n : ℕ} (nlo : 2 ≤ index N) (start : N≤n) :
    chosen (index N) n⊆primes n ∧
    gain (index N)*((primes n) \ chosen (index N) n).card≤3*n := by
  have nz : N≠0 := by rintro rfl; norm_num [index] at nlo
  have base : 4^(2*index N)≤n := by
    rw [pow_mul]
    exact (Nat.pow_log_le_self 16 nz).trans start
  have par := parameters nlo base
  rw [←windows n]
  exact ⟨certified_prime par.1 par.2.1,par.2.2⟩

theorem log_scale {N : ℕ} (np : 1≤N) :
    logBound N≤12*(index N+1:ℕ) := by
  have pos : 0<(N:ℝ) := by exact_mod_cast np
  have bound := Nat.lt_pow_succ_log_self (by decide : 1<16) N
  have large : (N:ℝ)<16^((index N)+1) := by exact_mod_cast bound
  have h := (log_lt_log pos large).le
  rw [log_pow] at h
  have l2 := log_two_lt_d9
  have l16 : log (16:ℝ)=4*log 2 := by rw [show (16:ℝ)=2^4 by norm_num,log_pow]; norm_num
  rw [l16] at h
  unfold logBound
  push_cast
  rw [log_pow,log_mul (by norm_num) pos.ne']
  have u := mul_le_mul_of_nonneg_left l2.le (show 0≤(index N:ℝ)+1 by positivity)
  push_cast at h ⊢
  nlinarith only [h,l2,u,Nat.cast_nonneg (index N) (α:=ℝ)]

/-- At least a fixed fraction of the rows in every sufficiently large short
block retain all but an arbitrarily prescribed inverse power of the log scale
of their actual prime count. The witnesses are certified by the residue test. -/
theorem moving_capture (a : ℝ) (ha : 1/3<a) (hb : a<1) (s : ℕ) :
    ∀ᶠ N : ℕ in atTop,
    let K := index N
    let m := ⌈(N:ℝ)^a⌉₊
    ∃ J ⊆ range m, m≤98*J.card ∧ ∀ j∈J,
      chosen K (N+j) ⊆ primes (N+j) ∧
      K^s*((primes (N+j)) \ chosen K (N+j)).card ≤ (primes (N+j)).card ∧
      (N:ℝ)≤4*(chosen K (N+j)).card*logBound N := by
  filter_upwards [power_block a ha hb,index_lim.eventually (gain_growth (s+3)),
    index_lim.eventually_ge_atTop 512,eventually_ge_atTop (2:ℕ)] with N block grow huge n2
  let K := index N
  let m := ⌈(N:ℝ)^a⌉₊
  change K^(s+3)≤gain K at grow
  change 512≤K at huge
  obtain ⟨_,short,frac,rich⟩ := block
  refine ⟨richIndices N m,filter_subset ..,frac,?_⟩
  intro j hj
  have jsize := mem_range.mp (mem_filter.mp hj).1
  change j < m at jsize
  change 4*m≤N at short
  let n := N+j
  have nrange : n≤2*N := by dsimp [n]; omega
  obtain ⟨sub,cap⟩ := single_row (N:=N) (show 2 ≤ index N by omega) (Nat.le_add_right N j)
  let D := ((primes n) \ chosen K n).card
  let P := (primes n).card
  let C := (chosen K n).card
  have cnt : C+D=P := by
    dsimp [C,D,P,K,n]; exact (Nat.add_comm ..).trans (card_sdiff_add_card_eq_card sub)
  have supply : (N:ℝ)≤2*P*logBound N := rich j hj
  have bound := log_scale (show 1≤N by omega)
  have lp : 0≤logBound N := by unfold logBound; apply log_nonneg; exact_mod_cast (by nlinarith : 1≤(2*N)^2)
  have natural : K^(s+3)*D≤6*N :=
    ((Nat.mul_le_mul_right D grow).trans cap).trans (by change 3*n≤6*N; omega)
  have k2 : 144*(K+1)≤K^3 := by nlinarith only [Nat.pow_le_pow_left huge 2,Nat.mul_le_mul_right (K^2) huge,huge,Nat.mul_le_mul_right K huge]
  have factor : 144*(K+1)*K^s*D≤6*N := by
    rw [pow_add] at natural
    calc _ ≤ K^3*K^s*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ k2)
         _ = K^s*K^3*D := by ring
         _ ≤ _ := natural
  have kd : 24*(K+1)*K^s*D≤N := by nlinarith only [factor]
  have kdR : 24*((K:ℝ)+1)*(K:ℝ)^s*D≤N := by exact_mod_cast kd
  change logBound N≤12*((index N+1:ℕ):ℝ) at bound
  push_cast at bound
  change logBound N≤12*((K:ℝ)+1) at bound
  have md := mul_le_mul_of_nonneg_right bound (show 0≤(K:ℝ)^s*D by positivity)
  have ppos : 0<logBound N := by unfold logBound; apply log_pos; exact_mod_cast (by nlinarith : 1<(2*N)^2)
  have rel : K^s*D≤P := by
    have le : (K:ℝ)^s*D≤P := by
      apply le_of_mul_le_mul_right (a:=logBound N) _ ppos
      nlinarith only [supply,kdR,md]
    exact_mod_cast le
  have four : 48*(K+1)*D≤N := by
    have k3 : 288*(K+1)≤K^3 := by nlinarith only [Nat.mul_le_mul_right (K^2) huge,Nat.mul_le_mul_right K huge,huge]
    have one : 1≤K^s := Nat.one_le_pow _ _ (by omega)
    have h := Nat.mul_le_mul (k3.trans (Nat.le_mul_of_pos_left _ one)) (le_refl D)
    rw [pow_add] at natural
    nlinarith only [h,natural]
  have fR : 48*((K:ℝ)+1)*D≤N := by exact_mod_cast four
  have mD := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg D (α:=ℝ))
  have cntR : (C:ℝ)+D=P := by exact_mod_cast cnt
  refine ⟨sub,rel,?_⟩
  change (N:ℝ)≤4*C*logBound N
  nlinarith only [supply,fR,mD,congrArg (·*logBound N) cntR]

#print axioms single_row
#print axioms moving_capture
end LocalLegendre.FermatAdaptive
