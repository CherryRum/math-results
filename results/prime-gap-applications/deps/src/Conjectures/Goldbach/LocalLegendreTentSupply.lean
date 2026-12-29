import Conjectures.Goldbach.LocalLegendreTent
import Conjectures.Goldbach.LocalLegendreHaarSupply

/-! Transfer a lower bound from two long prime-counting windows to a
positive lower bound on the density of a triangular window. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar

theorem tent_supply {N d : ℕ} (hn : 2≤N) (hd : 7≤d)
    (supply : (N:ℝ)/(12*log N) ≤ (mass N d:ℝ)/(2:ℝ)^d) :
    1/(20480*log N) ≤ density (N^2) (span N (d+1)) := by
  let x := N^2
  let H := span N d
  let b := span N (d-7)
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have eqn : H=128*b := by
    change 2^d*N=128*(2^(d-7)*N)
    conv_lhs => rw [show d=(d-7)+7 by omega,pow_add]
    ring
  have nb : N≤b := by
    change N≤2^(d-7)*N
    simpa only [one_mul] using Nat.mul_le_mul_right N (Nat.one_le_pow (d-7) 2 (by decide))
  have next : span N (d+1)=2*H := by simp only [span,H,pow_succ]; ring
  have c1 := count_contained (a:=x) (b:=x) (h:=H) (k:=2*H) le_rfl (by omega)
  have c2 := count_contained (a:=x) (b:=x+N) (h:=H) (k:=2*H) (by omega) (by omega)
  have total : mass N d≤2*shortCount x (2*H) := by change shortCount x H+shortCount (x+N) H≤_; omega
  have rawBound := (div_le_div_iff₀ (by positivity) (by positivity)).mp supply
  have castH : (H:ℝ)=(2:ℝ)^d*N := by simp [H,span]
  have tr : (mass N d:ℝ)≤2*(shortCount x (2*H):ℝ) := by exact_mod_cast total
  have countLow : (H:ℝ)≤24*(shortCount x (2*H):ℝ)*log N := by
    rw [castH]; nlinarith only [rawBound,mul_le_mul_of_nonneg_right tr lp.le]
  have cover := interval_upper x b (by omega)
  have bl := log_le_log np (Nat.cast_le (α:=ℝ) |>.mpr nb)
  have cap := cover.trans (div_le_div_of_nonneg_left (by positivity) lp bl)
  have trim := (le_div_iff₀ lp).mp cap
  have breal : (H:ℝ)=128*b := by exact_mod_cast eqn
  have each (i : ℕ) (hi : i∈range b) : (H:ℝ)/(40*log N) ≤ shortCount (x+i) (2*H) := by
    have ik := mem_range.mp hi
    have sub := count_contained (a:=x) (b:=x) (h:=i) (k:=b) le_rfl (by omega)
    have same := join x i (2*H)
    have more := count_contained (a:=x) (b:=x) (h:=2*H) (k:=i+2*H) le_rfl (by omega)
    have bound : shortCount x (2*H) ≤ shortCount x b+shortCount (x+i) (2*H) := by omega
    have rb : (shortCount x (2*H):ℝ)≤(shortCount x b:ℝ)+shortCount (x+i) (2*H) := by exact_mod_cast bound
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [countLow,trim,breal,mul_le_mul_of_nonneg_right rb lp.le,Nat.cast_nonneg (α:=ℝ) b]
  have small := sum_le_sum each
  simp only [sum_const,card_range,nsmul_eq_mul] at small
  have more : ∑i∈range b,(shortCount (x+i) (2*H):ℝ) ≤ tent x (2*H) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.cast_nonneg _)
  rw [next]; change 1/(20480*log N) ≤ tent x (2*H)/((2*H:ℕ):ℝ)^2
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by
    have : 0<(H:ℝ) := by rw [breal]; exact_mod_cast (show 0<128*b by omega)
    positivity)).mpr
  have weighted := mul_le_mul_of_nonneg_right (small.trans more) (show 0≤40*log N by positivity)
  have cancel : (b:ℝ)*((H:ℝ)/(40*log N))*(40*log N)=b*H := by field_simp
  rw [cancel] at weighted
  nlinarith only [weighted,breal,mul_left_comm (128:ℝ) (b:ℝ) (H:ℝ),congrArg (fun z:ℝ => z*H) breal]

theorem effective_tent_supply {N : ℕ} (hn : 65536≤N) :
    1/(20480*log N) ≤ density (N^2) (span N (blockDepth N+1)) := by
  have cover : 3*N≤2^(blockDepth N) := Nat.le_pow_clog (by decide) _
  have hd : 7≤blockDepth N := by
    by_contra! low
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (show blockDepth N≤6 by omega)
    omega
  apply tent_supply (by omega) hd
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by
    have := log_pos (show 1<(N:ℝ) by exact_mod_cast (show 1<N by omega)); positivity)
    (by have := log_pos (show 1<(N:ℝ) by exact_mod_cast (show 1<N by omega)); linarith)).trans (endpoint_supply hn)

#print axioms effective_tent_supply
end LocalLegendre.BlockTrace.HalfHaar
