import Conjectures.Goldbach.LocalLegendreHaarLogGap
import Conjectures.Goldbach.LocalLegendreHaarSignal

/-! A signed first moment retains cancellation. The unconditional estimate
and the level forced by an empty square differ by one logarithm. -/
noncomputable section
open Real Filter Finset
namespace LocalLegendre.BlockTrace.HalfHaar

def signedSum (f : ℕ → ℕ → ℝ) (a h k : ℕ) : ℝ := ∑i∈range (k+1), f (a+i) h

def raw (a h : ℕ) : ℝ := detail a h

private theorem persistent_sum {f : ℕ → ℕ → ℝ} {t l b : ℝ} {a h : ℕ}
    (tp : 0<t) (bp : 0≤b) (lg : l/2≤log t) (all : ∀i ≤ reach t, b ≤ f (a+i) h) :
    (t*l/32)*b ≤ signedSum f a h (reach t) := by
  have each (i : ℕ) (hi : i∈range (reach t+1)) : b ≤ f (a+i) h :=
    all i (Nat.le_of_lt_succ (mem_range.mp hi))
  apply le_trans _ (sum_le_sum each)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  apply mul_le_mul_of_nonneg_right _ bp
  have rem : t*log t/16<(reach t:ℝ)+1 := Nat.lt_floor_add_one _
  nlinarith only [rem,mul_le_mul_of_nonneg_left lg tp.le]

theorem signed_cap {N h : ℕ} (hn : 4≤N) (nh : N≤h) (hi : h≤N^3) (a : ℕ) :
    signedSum raw a h (reach ((h:ℝ)/(96*(log N)^2))) ≤ 4*(h:ℝ)^2/(log N)^2 := by
  let t := (h:ℝ)/(96*(log N)^2)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast (show 1<N by omega))
  have lg := log_le_log (zero_lt_one.trans (show 1<(N:ℝ) by exact_mod_cast (show 1<N by omega)))
    (show (N:ℝ)≤h by exact_mod_cast nh)
  have each (i : ℕ) (_ : i∈range (reach t+1)) : raw (a+i) h ≤ 2*(h:ℝ)/log N := by
    have cap := (interval_upper (a+i+h) h (by omega)).trans
      (div_le_div_of_nonneg_left (by positivity) lp lg)
    simp only [raw,detail,Int.cast_sub,Int.cast_natCast]
    linarith only [cap,Nat.cast_nonneg (α:=ℝ) (shortCount (a+i) h)]
  apply (sum_le_sum each).trans
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  apply (mul_le_mul_of_nonneg_right (reach_cap hn nh hi) (by positivity)).trans_eq
  ring

/-- The same witness scale forces a signed sum in raw counts and one in
the regularized Jacobi weights. No positive parts are taken in either sum. -/
theorem empty_forces_signed {α : ℝ} (ha : 1/6<α) (ha' : α<1) :
    ∀ᶠ N : ℕ in atTop, rowPrimes N=0 →
      ∃ j a : ℕ, (a=N^2 ∨ a=N^2+N) ∧ (span N j:ℝ)≤3*(N:ℝ)^α*N ∧
        let h := (span N j:ℝ)
        let k := reach (h/(96*(log N)^2))
        3*h^2/(128*96^2*(log N)^3) ≤ signedSum raw a (span N j) k ∧
        h^2/(128*96^2*(log N)^3) ≤ signedSum (signalJump (signalOrder N)) a (span N j) k := by
  filter_upwards [empty_forces_persistent_jump ha ha',eventually_ge_atTop (2:ℕ)] with N forced hn
  intro empty
  obtain ⟨j,a,start,size,one,lg,all⟩ := forced empty
  refine ⟨j,a,start,size,?_⟩
  let h := span N j
  let t := (h:ℝ)/(96*(log N)^2)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have tp : 0<t := lt_of_lt_of_le zero_lt_one one
  have a3 : 3≤a := by rcases start with v|v <;> rw [v] <;> nlinarith only [hn]
  have cap : 192*(log N)^2≤(2:ℝ)^(signalOrder N) := (Nat.le_ceil _).trans (by
    have rawPow : ⌈192*(log N)^2⌉₊≤2^(signalOrder N) := Nat.le_pow_clog (by decide) _
    exact_mod_cast rawPow)
  have err := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) h) (by positivity : 0<192*(log N)^2) cap
  have half : (h:ℝ)/(192*(log N)^2)=t/2 := by dsimp [t]; ring
  have soft (i : ℕ) (ik : i ≤ reach t) : t/4 ≤ signalJump (signalOrder N) (a+i) h := by
    have close := (abs_le.mp (signalJump_error (signalOrder N) (a+i) h (by omega))).1
    have actual := all i ik
    change 3*t/4 ≤ (detail (a+i) h:ℝ) at actual
    linarith only [half,err,close,actual]
  constructor
  · apply le_trans _ (persistent_sum (f:=raw) tp (by positivity : 0≤3*t/4) lg all)
    apply le_of_eq; dsimp [t,h]; field_simp [lp.ne']; ring
  · apply le_trans _ (persistent_sum tp (by positivity : 0≤t/4) lg soft)
    apply le_of_eq; dsimp [t,h]; field_simp [lp.ne']; ring

#print axioms signed_cap
#print axioms empty_forces_signed
end LocalLegendre.BlockTrace.HalfHaar
