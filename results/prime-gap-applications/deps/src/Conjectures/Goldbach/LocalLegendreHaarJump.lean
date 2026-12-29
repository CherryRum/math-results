import Conjectures.Goldbach.LocalLegendreHalfWindowHaar

/-! An empty square forces a positive jump in raw prime density at a
specific pair of adjacent intervals of intermediate length. -/
noncomputable section
open Real Finset Filter
namespace LocalLegendre.BlockTrace.HalfHaar
open AnalyticNumberTheory.PrimeDistribution

private theorem depth_bounds {N K : ℕ} (hn : 6≤N) (kp : 0<K) (kn : K≤N) :
    (blockDepth K:ℝ)≤4*log N ∧ 2^(blockDepth K-1)<3*K := by
  let d := blockDepth K
  have pred := Nat.pow_pred_clog_lt_self 2 (show 1<3*K by omega)
  change 2^(d-1)<3*K at pred
  have cover : 3*K≤2^d := Nat.le_pow_clog (by decide) _
  have dn : d≠0 := by intro z; rw [z] at cover; simp at cover; omega
  have upper : 2^d≤6*N := by rw [show d=(d-1)+1 by omega,pow_succ]; omega
  have lg := log_le_log (by positivity : 0<(2:ℝ)^d) (show (2:ℝ)^d ≤ 6*N by exact_mod_cast upper)
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  rw [log_pow,log_mul (by norm_num) np.ne'] at lg
  have six := log_le_log (by norm_num : 0<(6:ℝ)) (show (6:ℝ)≤N by exact_mod_cast hn)
  exact ⟨by change (d:ℝ)≤_; nlinarith only [lg,six,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg d)],pred⟩

/-- The bound concerns one adjacent pair, with no zero counts assumed
outside the initial square. The power α may be arbitrarily close to 1/6. -/
theorem empty_forces_adjacent_jump {α : ℝ} (ha : 1/6<α) (ha' : α<1) :
    ∀ᶠ N : ℕ in atTop, rowPrimes N=0 →
      ∃ j a : ℕ, (a=N^2 ∨ a=N^2+N) ∧
        (span N j:ℝ)≤3*(N:ℝ)^α*N ∧
        (span N j:ℝ)/(96*(log N)^2)<(detail a (span N j):ℝ) := by
  have bulk := mass_lower (α:=α) (b:=1/6) (by linarith) ha' (by norm_num) (by norm_num)
    (huxley_primePi_shortInterval (by linarith) (by linarith))
  filter_upwards [bulk,widths (α:=α) (b:=1) (by linarith) ha' (by norm_num),
    eventually_ge_atTop (6:ℕ)] with N mean sizes hn
  intro empty
  let K := width α N
  let d := blockDepth K
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast (show 1<N by omega))
  have kp : 0<K := Nat.ceil_pos.mpr (by positivity)
  have kn : K≤N := by exact_mod_cast (show (K:ℝ)≤N by simpa only [one_mul] using sizes.2.2)
  have kw : (K:ℝ)≤(N:ℝ)^α := by linarith only [sizes.2.1]
  obtain ⟨dl,pred⟩ := depth_bounds hn kp kn
  have sup := supply_of_mass (by omega : 2≤N) kp kn (by norm_num : 0≤1-3*(1/6:ℝ)) mean
  rw [show (1-3*(1/6:ℝ))*N/(6*log N)=N/(12*log N) by ring] at sup
  by_contra! noJump
  let unit := (N:ℝ)/(96*(log N)^2)
  have atLevel (j : ℕ) (hj : j∈range d) : weightAt j*(contrast N j:ℝ) ≤ unit := by
    have ju : 2^j≤3*K := (Nat.pow_le_pow_right (by decide : 0<2)
      (show j≤d-1 by have := mem_range.mp hj; omega)).trans pred.le
    have w : (span N j:ℝ)≤3*(N:ℝ)^α*N := by
      change ((2^j*N:ℕ):ℝ)≤_
      push_cast
      exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast ju : (2:ℝ)^j≤3*K)
        (by linarith only [kw])) np.le
    have l := noJump j (N^2) (Or.inl rfl) w
    have r := noJump j (N^2+N) (Or.inr rfl) w
    have scale : (span N j:ℝ)/(96*(log N)^2)=(2:ℝ)^j*unit := by
      simp [span,unit,mul_div_assoc]
    rw [scale] at l r
    have c : (contrast N j:ℝ)≤(2:ℝ)^(j+1)*unit := by
      simp only [contrast,Int.cast_add]; rw [pow_succ (2:ℝ) j]; linarith only [l,r]
    rw [weightAt,one_div,inv_pow,←div_eq_inv_mul]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [c])
  have s := sum_le_sum atLevel
  have idn := telescope N d
  rw [empty,Nat.cast_zero,zero_add] at idn
  simp only [sum_const,card_range,nsmul_eq_mul] at s
  have up : (mass N d:ℝ)/(2:ℝ)^d ≤ (4*log N)*unit :=
    idn.trans_le (s.trans (mul_le_mul_of_nonneg_right dl (by dsimp [unit]; positivity)))
  have eqn : (4*log N)*unit=N/(24*log N) := by dsimp [unit]; field_simp; ring
  rw [eqn] at up
  have small : (N:ℝ)/(24*log N)<N/(12*log N) :=
    div_lt_div_of_pos_left np (by positivity) (by linarith only [lp])
  exact small.not_ge (sup.trans up)

#print axioms empty_forces_adjacent_jump
end LocalLegendre.BlockTrace.HalfHaar
