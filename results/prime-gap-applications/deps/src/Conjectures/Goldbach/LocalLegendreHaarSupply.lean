import Conjectures.Goldbach.LocalLegendreHalfWindowHaar
import Conjectures.Goldbach.LocalLegendreEffectiveBlocks

/-! Effective mass at the actual rounded dyadic endpoint, counting the
common interior of the two long intervals. -/
noncomputable section
open Real Finset
namespace LocalLegendre.BlockTrace.HalfHaar
open AnalyticNumberTheory.SieveMethods

theorem endpoint_supply {N : ℕ} (hn : 65536≤N) :
    (N:ℝ)/(6*log N)≤(mass N (blockDepth N):ℝ)/(2:ℝ)^(blockDepth N) := by
  let d := blockDepth N
  let x := N^2
  let H := span N d
  let U := x+H
  let L := x+N
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast (show 1<N by omega))
  have cover : 3*N≤2^d := Nat.le_pow_clog (by decide) _
  have high : 2^d≤6*N := by
    have pred := Nat.pow_pred_clog_lt_self 2 (show 1<3*N by omega)
    change 2^(d-1)<3*N at pred
    have dn : d≠0 := by intro z; rw [z] at cover; simp at cover; omega
    rw [show d=(d-1)+1 by omega,pow_succ]; omega
  have hl : 3*N^2≤H := by dsimp [H,span]; nlinarith only [Nat.mul_le_mul_right N cover]
  have hu : H≤6*N^2 := by dsimp [H,span]; nlinarith only [Nat.mul_le_mul_right N high]
  have ub : U≤2^3*N^2 := by dsimp [U,x]; nlinarith only [hu]
  have up : 0<(U:ℝ) := by dsimp [U,x]; positivity
  have logs := log_le_log up (Nat.cast_le (α:=ℝ) |>.mpr ub)
  push_cast at logs
  rw [log_mul (by norm_num) (by positivity : (N:ℝ)^2≠0),log_pow] at logs
  rw [show log (8:ℝ)=3*log 2 by rw [show (8:ℝ)=2^3 by norm_num,log_pow]; norm_num] at logs
  have l2 := log_le_log (by norm_num : 0<(2:ℝ)^16) (show (2:ℝ)^16≤N by exact_mod_cast hn)
  rw [log_pow] at l2
  norm_num only [Nat.cast_ofNat] at l2 logs
  have logbound : log U≤(35/16)*log N := by linarith only [l2,logs]
  have top := Chebyshev.pi_ge_of_four_le (n:=U) (by dsimp [U,x]; nlinarith only [hn])
  have tp := (div_le_iff₀ (log_pos (show 1<(U:ℝ) by exact_mod_cast (show 1<U by dsimp [U,x]; nlinarith only [hn])))).mp top
  have lower : (63/200:ℝ)*U≤(U.primeCounting:ℝ)*log N := by
    nlinarith only [tp,mul_le_mul_of_nonneg_left logbound (Nat.cast_nonneg U.primeCounting),
      mul_le_mul_of_nonneg_right log_two_gt_d9.le up.le]
  have lgt : 1<(L:ℝ) := by exact_mod_cast (show 1<L by dsimp [L,x]; nlinarith only [hn])
  have head := brun_titchmarsh_primeCounting (x:=0) (y:=(L:ℝ)) le_rfl lgt
  simp only [zero_add,Nat.floor_natCast,Nat.floor_zero,Nat.primeCounting_zero,Nat.cast_zero,sub_zero] at head
  have loglo := log_le_log (by positivity : 0<(N:ℝ)^2)
    (show (N:ℝ)^2≤L by dsimp [L,x]; push_cast; linarith only [np])
  rw [log_pow] at loglo
  norm_num only [Nat.cast_ofNat] at loglo
  have upper : (L.primeCounting:ℝ)*log N≤L := by
    linarith only [(le_div_iff₀ (log_pos lgt)).mp head,mul_le_mul_of_nonneg_left loglo (Nat.cast_nonneg L.primeCounting)]
  have cn (a h : ℕ) : (shortCount a h:ℝ)=((a+h).primeCounting:ℝ)-a.primeCounting := by
    have c : shortCount a h=(a+h).primeCounting-a.primeCounting := FactorCensus.strip_card ..
    rw [c,Nat.cast_sub (Nat.monotone_primeCounting (Nat.le_add_right ..))]
  have count : 2*((U.primeCounting:ℝ)-L.primeCounting) ≤ (mass N d:ℝ) := by
    simp only [mass,Nat.cast_add,cn]
    have left := Nat.cast_le (α:=ℝ) |>.mpr (Nat.monotone_primeCounting (Nat.le_add_right x N))
    have right := Nat.cast_le (α:=ℝ) |>.mpr (Nat.monotone_primeCounting (show x+H≤x+N+H by omega))
    change 2*((U.primeCounting:ℝ)-L.primeCounting)≤((x+H).primeCounting:ℝ)-x.primeCounting+(((x+N+H).primeCounting:ℝ)-L.primeCounting)
    dsimp [U,L]; linarith only [left,right]
  have size : 100*(N:ℝ)≤(N:ℝ)^2 := by
    have n100 : (100:ℝ)≤N := by exact_mod_cast (show 100≤N by omega)
    nlinarith only [mul_le_mul_of_nonneg_right n100 np.le]
  have width : 3*(N:ℝ)^2≤H := by exact_mod_cast hl
  have sum := mul_le_mul_of_nonneg_right count lp.le
  rw [show (U:ℝ)=(x:ℝ)+H from Nat.cast_add ..] at lower
  rw [show (L:ℝ)=(x:ℝ)+N from Nat.cast_add ..] at upper
  have xeq : (x:ℝ)=(N:ℝ)^2 := Nat.cast_pow _ _
  rw [xeq] at upper lower
  have bound : (H:ℝ)≤6*(mass N d:ℝ)*log N := by nlinarith only [lower,upper,sum,width,size]
  change (N:ℝ)/(6*log N)≤(mass N d:ℝ)/(2:ℝ)^d
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  change (((2^d*N:ℕ):ℝ))≤_ at bound
  push_cast at bound
  linarith only [bound]

#print axioms endpoint_supply
end LocalLegendre.BlockTrace.HalfHaar
