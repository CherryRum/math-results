import Conjectures.Goldbach.LocalLegendreTentSupply
import Conjectures.Goldbach.LocalLegendreHaarPrefix

noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar
open AnalyticNumberTheory.PrimeDistribution

private theorem extract {N K : ℕ} (hn : 12≤N) (kp : 1<K) (kn : K≤N) (empty : rowPrimes N=0)
    (source : 1/(20480*log N) ≤ density (N^2) (span N (blockDepth K+1))) :
    ∃ j ≤ blockDepth K, ∃ a ∈ ({N^2,N^2+span N j}:Finset ℕ), span N j≤6*K*N ∧
      (span N j:ℝ)^2/(100000*(log N)^2) < fullJump a (span N j) := by
  let d := blockDepth K
  have cover : 3*K≤2^d := Nat.le_pow_clog (by decide) _
  have dn : d≠0 := by intro z; rw [z] at cover; simp at cover; omega
  have pred := Nat.pow_pred_clog_lt_self 2 (show 1<3*K by omega)
  change 2^(d-1)<3*K at pred
  have upper : 2^d≤6*K := by rw [show d=(d-1)+1 by omega,pow_succ]; omega
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast (show 1<N by omega))
  have sq : 2^(d+1)≤N^2 := by rw [pow_succ]; nlinarith only [upper,kn,Nat.mul_le_mul_right N hn]
  have lg := log_le_log (by positivity : 0<(2:ℝ)^(d+1)) (show (2:ℝ)^(d+1)≤(N:ℝ)^2 by exact_mod_cast sq)
  rw [log_pow,log_pow] at lg
  norm_num only [Nat.cast_ofNat] at lg
  have depthCap : ((d+1:ℕ):ℝ)≤4*log N := by
    nlinarith only [lg,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (d+1)),lp]
  let u := 1/(100000*(log N)^2)
  have room : ((d+1:ℕ):ℝ)*u < 1/(20480*log N) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right depthCap (by dsimp [u]; positivity)) _
    dsimp [u]; field_simp [lp.ne']; nlinarith only [lp]
  obtain ⟨j,hj,a,start,excess⟩ := forced_scale (by omega : 0<N) empty (room.trans_le source)
  have jd : j≤d := by omega
  refine ⟨j,jd,a,start,Nat.mul_le_mul_right N ((Nat.pow_le_pow_right (by decide : 0<2) jd).trans upper),?_⟩
  dsimp [u] at excess
  convert excess using 1 <;> ring

/-- An explicit sufficient criterion on the whole tail, with the initial
segment covered by the original Lean primality certificates. -/
theorem all_rows_of_full_average
    (cap : ∀N : ℕ, 65536≤N → ∀j ≤ blockDepth N, ∀a ∈ ({N^2,N^2+span N j}:Finset ℕ),
      fullJump a (span N j) ≤ (span N j:ℝ)^2/(100000*(log N)^2)) :
    ∀N : ℕ, 1≤N → ∃p:ℕ, p.Prime ∧ N^2<p ∧ p<(N+1)^2 := by
  intro N hn
  apply PackedRows.witness_of_row
  by_cases big : 65536≤N
  · by_contra! empty
    obtain ⟨j,jd,a,start,_,large⟩ := extract (by omega : 12≤N) (by omega : 1<N) le_rfl
      (by omega) (effective_tent_supply big)
    exact large.not_ge (cap N big j jd a start)
  · exact PackedRows.before_haar_threshold hn (by omega)

/-- At intermediate widths the average runs over exactly h distinct starts. -/
theorem empty_forces_full_average {α : ℝ} (ha : 1/6<α) (ha' : α<1) :
    ∀ᶠ N : ℕ in atTop, rowPrimes N=0 →
      ∃j a : ℕ, (a=N^2 ∨ a=N^2+span N j) ∧ (span N j:ℝ)≤6*(N:ℝ)^α*N ∧
        (span N j:ℝ)^2/(100000*(log N)^2) < fullJump a (span N j) := by
  have pos : 0<α := by linarith
  have bulk := mass_lower (α:=α) (b:=1/6) pos ha' (by norm_num) (by norm_num)
    (huxley_primePi_shortInterval (by linarith) (by linarith))
  have grows := (tendsto_rpow_atTop pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [bulk,widths (α:=α) (b:=1) pos ha' (by norm_num),grows.eventually_ge_atTop 256,
    eventually_ge_atTop (12:ℕ)] with N mean sizes big hn
  intro empty
  let K := width α N
  have kbig : 64≤K := by
    change 256≤(N:ℝ)^α at big
    have : (64:ℝ)≤K := by linarith only [big,sizes.1]
    exact_mod_cast this
  have kn : K≤N := by exact_mod_cast (show (K:ℝ)≤N by simpa only [one_mul] using sizes.2.2)
  have hd : 7≤blockDepth K := by
    have m := Nat.clog_mono_right 2 (show 192≤3*K by omega)
    exact (by decide : 7≤Nat.clog 2 192).trans m
  have sup := supply_of_mass (by omega : 2≤N) (by omega : 0<K) kn (by norm_num : 0≤1-3*(1/6:ℝ)) mean
  rw [show (1-3*(1/6:ℝ))*N/(6*log N)=N/(12*log N) by ring] at sup
  obtain ⟨j,_,a,start,size,excess⟩ := extract hn (by omega : 1<K) kn empty (tent_supply (by omega) hd sup)
  have kw : (K:ℝ)≤(N:ℝ)^α := by linarith only [sizes.2.1]
  refine ⟨j,a,by simpa using start,?_,excess⟩
  exact (by exact_mod_cast size : (span N j:ℝ)≤6*(K:ℝ)*N).trans
    (mul_le_mul_of_nonneg_right (by linarith only [kw]) (Nat.cast_nonneg _))

#print axioms all_rows_of_full_average
#print axioms empty_forces_full_average
end LocalLegendre.BlockTrace.HalfHaar
