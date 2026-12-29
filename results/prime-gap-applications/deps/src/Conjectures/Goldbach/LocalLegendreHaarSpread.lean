import Conjectures.Goldbach.LocalLegendreHaarJump
import Conjectures.Goldbach.LocalLegendreFringeBudget

/-! Propagate a single jump to nearby starts using only primes at the
central boundary. The resulting local moment gains a logarithm. -/
noncomputable section
open Real Finset Filter
namespace LocalLegendre.BlockTrace.HalfHaar

private theorem shift_count (a h k : ℕ) :
    shortCount a h+shortCount (a+h) k = shortCount a k+shortCount (a+k) h := by
  rw [join,join,Nat.add_comm h k]

theorem shift_detail (a h k : ℕ) :
    detail (a+k) h = detail a h + shortCount (a+2*h) k +
      shortCount a k - 2*(shortCount (a+h) k:ℤ) := by
  have l := shift_count a h k
  have r := shift_count (a+h) h k
  rw [show a+h+h=a+2*h by omega,show a+h+k=a+k+h by omega] at r
  unfold detail
  omega

def reach (t : ℝ) := ⌊t*log t/16⌋₊

def localMoment (q a h k : ℕ) : ℝ :=
  ∑i∈range (k+1), (max 0 (detail (a+i) h:ℝ))^q

theorem jump_persists {a h : ℕ} {t : ℝ} (one : 1≤t) (large : 32≤log t)
    (jump : t≤(detail a h:ℝ)) (i : ℕ) (hi : i ≤ reach t) :
    3*t/4 ≤ (detail (a+i) h:ℝ) := by
  let k := reach t
  have tp : 0<t := by linarith
  have lp : 0<log t := by linarith
  have s : 0≤t*log t/16 := by positivity
  have up : (k:ℝ)≤t*log t/16 := Nat.floor_le s
  have rem : t*log t/16<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have kt : t≤k := by nlinarith only [rem,one,mul_le_mul_of_nonneg_left large tp.le]
  have kl := log_le_log tp kt
  have ktwo : 2≤k := by
    by_contra! hn
    have le : (k:ℝ)≤1 := by exact_mod_cast (show k≤1 by omega)
    have := log_le_log tp (kt.trans le); rw [log_one] at this; linarith
  have lk : 0<log k := lp.trans_le kl
  have cap := interval_upper (a+h) k ktwo
  have edge : 2*(shortCount (a+h) k:ℝ)≤t/4 := by
    have prod := (le_div_iff₀ lk).mp cap
    have mul := mul_le_mul_of_nonneg_left kl tp.le
    apply (le_of_mul_le_mul_right _ lk)
    linarith only [prod,up,mul]
  change i≤k at hi
  have mono : shortCount (a+h) i ≤ shortCount (a+h) k := by
    have eqn := join (a+h) i (k-i); rw [Nat.add_sub_of_le hi] at eqn; omega
  have sh : (detail (a+i) h:ℝ)=(detail a h:ℝ)+shortCount (a+2*h) i+shortCount a i-2*shortCount (a+h) i := by
    exact_mod_cast shift_detail a h i
  linarith only [jump,sh,edge,Nat.cast_le (α:=ℝ) |>.mpr mono,Nat.cast_nonneg (α:=ℝ) (shortCount (a+2*h) i),Nat.cast_nonneg (α:=ℝ) (shortCount a i)]

theorem jump_spreads (q : ℕ) {a h : ℕ} {t : ℝ} (one : 1≤t) (large : 32≤log t)
    (jump : t≤(detail a h:ℝ)) :
    (t*log t/16)*(3*t/4)^q ≤ localMoment q a h (reach t) := by
  have tp : 0<t := by linarith
  have rem : t*log t/16<((reach t:ℕ):ℝ)+1 := Nat.lt_floor_add_one _
  have each (i : ℕ) (hi : i∈range (reach t+1)) : (3*t/4)^q≤(max 0 (detail (a+i) h:ℝ))^q :=
    pow_le_pow_left₀ (by positivity) ((jump_persists one large jump i (by have := mem_range.mp hi; omega)).trans (le_max_right ..)) q
  apply le_trans _ (sum_le_sum each)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right rem.le (by positivity)

/-- A single empty square forces a localized lower bound on every positive
part moment. Both the starting point and the allowed widths are specified. -/
theorem empty_forces_persistent_jump {α : ℝ} (ha : 1/6<α) (ha' : α<1) :
    ∀ᶠ N : ℕ in atTop, rowPrimes N=0 →
      ∃ j a : ℕ, (a=N^2 ∨ a=N^2+N) ∧ (span N j:ℝ)≤3*(N:ℝ)^α*N ∧
        let t := (span N j:ℝ)/(96*(log N)^2)
        1≤t ∧ log (N:ℝ)/2≤log t ∧ ∀i ≤ reach t, 3*t/4 ≤ (detail (a+i) (span N j):ℝ) := by
  have natTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have small := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/96)
  filter_upwards [empty_forces_adjacent_jump ha ha',natTop.eventually small,
    (tendsto_log_atTop.comp natTop).eventually_ge_atTop 64,eventually_ge_atTop (2:ℕ)] with N forced sm lg hn
  intro empty
  obtain ⟨j,a,start,width,jump⟩ := forced empty
  refine ⟨j,a,start,width,?_⟩
  let t := (span N j:ℝ)/(96*(log N)^2)
  change 1≤t ∧ log (N:ℝ)/2≤log t ∧ _
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  change ‖(log (N:ℝ))^(2:ℝ)‖ ≤ (1/96)*‖(N:ℝ)^(1/2:ℝ)‖ at sm
  rw [rpow_two,←sqrt_eq_rpow,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (sqrt_nonneg _)] at sm
  have widthLo : N ≤ span N j := by
    change N≤2^j*N
    simpa only [one_mul] using Nat.mul_le_mul_right N (show 1≤2^j from Nat.one_le_pow j 2 (by decide))
  have root : √(N:ℝ)≤t := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left sm (sqrt_nonneg (N:ℝ)),Real.sq_sqrt np.le,
      Nat.cast_le (α:=ℝ) |>.mpr widthLo]
  have tp := (sqrt_pos.mpr np).trans_le root
  have loglo := log_le_log (sqrt_pos.mpr np) root
  rw [log_sqrt np.le] at loglo
  have one : 1≤t := by
    have n1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    exact (by simpa using Real.sqrt_le_sqrt n1 : (1:ℝ)≤√(N:ℝ)).trans root
  exact ⟨one,loglo,jump_persists one (by change 64≤log (N:ℝ) at lg; linarith only [lg,loglo]) jump.le⟩

theorem empty_forces_local_moment (q : ℕ) {α : ℝ} (ha : 1/6<α) (ha' : α<1) :
    ∀ᶠ N : ℕ in atTop, rowPrimes N=0 →
      ∃ j a : ℕ, (a=N^2 ∨ a=N^2+N) ∧ (span N j:ℝ)≤3*(N:ℝ)^α*N ∧
        let t := (span N j:ℝ)/(96*(log N)^2)
        (t*log N/32)*(3*t/4)^q ≤ localMoment q a (span N j) (reach t) := by
  filter_upwards [empty_forces_persistent_jump ha ha'] with N force
  intro empty
  obtain ⟨j,a,start,width,one,lg,all⟩ := force empty
  refine ⟨j,a,start,width,?_⟩
  let t := (span N j:ℝ)/(96*(log N)^2)
  have tp : 0<t := lt_of_lt_of_le zero_lt_one one
  have rem : t*log t/16 < (reach t:ℝ)+1 := Nat.lt_floor_add_one _
  have each (i : ℕ) (hi : i∈range (reach t+1)) : (3*t/4)^q≤(max 0 (detail (a+i) (span N j):ℝ))^q :=
    pow_le_pow_left₀ (by positivity) ((all i (Nat.le_of_lt_succ (mem_range.mp hi))).trans (le_max_right ..)) _
  apply le_trans _ (sum_le_sum each)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change log (N:ℝ)/2≤log t at lg
  nlinarith only [rem,mul_le_mul_of_nonneg_left lg tp.le]

#print axioms jump_spreads
#print axioms empty_forces_local_moment
end LocalLegendre.BlockTrace.HalfHaar
