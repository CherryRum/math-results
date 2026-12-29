import Conjectures.Goldbach.LocalLegendreHaarJump
import Conjectures.Goldbach.LocalLegendreTwoHoles

/-! A positive approximation to the prime indicator using a signed Jacobi
sum. It needs no squarefree test or factorization of the integer. -/
noncomputable section
open Real Finset Filter
namespace LocalLegendre.BlockTrace.HalfHaar
open LocalLegendre.TwoHoles LocalLegendre.IntervalSieve

def signalWeight (s m : ℕ) : ℝ :=
  if m.Coprime 6 then (1/(1+(((signal m:ℝ)+2)/2)^2))^s else 0

private theorem cop_six {m : ℕ} (p : m.Prime) (hm : 3 < m) : m.Coprime 6 :=
  p.coprime_iff_not_dvd.mpr (fun dv => by
    rcases p.dvd_mul.mp (show m∣2*3 from dv) with d|d
    · have := Nat.le_of_dvd (by decide : 0<2) d; omega
    · have := Nat.le_of_dvd (by decide : 0<3) d; omega)

theorem signalWeight_bounds (s m : ℕ) (hm : 3 < m) :
    let bit : ℝ := if m.Prime then 1 else 0
    bit ≤ signalWeight s m ∧ signalWeight s m≤bit+(1/2)^s := by
  dsimp only
  by_cases p : m.Prime
  · have cop := cop_six p hm
    simp only [if_pos p,signalWeight,if_pos cop,(prime_iff (by omega) cop).mp p]
    norm_num
  · simp only [if_neg p,zero_add]
    by_cases cop : m.Coprime 6
    · rw [signalWeight,if_pos cop]
      obtain ⟨k,eqn⟩ := (classify (by omega : 1 < m) cop).1
      have ne := (prime_iff (by omega) cop).not.mp p
      have apart : 1≤(k+1)^2 := by
        have nz : k+1≠0 := by omega
        have pos := sq_pos_of_ne_zero nz; omega
      have val : ((signal m:ℝ)+2)/2=(k:ℝ)+1 := by rw [eqn]; push_cast; ring
      rw [val]
      refine ⟨by positivity,pow_le_pow_left₀ (by positivity) ?_ _⟩
      apply one_div_le_one_div_of_le (by norm_num)
      linarith only [show (1:ℝ)≤((k:ℝ)+1)^2 by exact_mod_cast apart]
    · simp [signalWeight,cop,show 0≤(1/2:ℝ)^s by positivity]

def signalMass (s a h : ℕ) : ℝ := ∑m∈interval a h, signalWeight s m

theorem signalMass_bounds (s a h : ℕ) (ha : 3≤a) :
    (shortCount a h:ℝ) ≤ signalMass s a h ∧
    signalMass s a h≤(shortCount a h:ℝ)+(h:ℝ)/(2:ℝ)^s := by
  let bit (m : ℕ) : ℝ := if m.Prime then 1 else 0
  have cnt : ∑m∈interval a h,bit m=(shortCount a h:ℝ) := by simp [bit,shortCount]
  have cr : (interval a h).card=h := by simp [interval]
  have entry (m : ℕ) (hm : m∈interval a h) := signalWeight_bounds s m (ha.trans_lt (mem_Ioc.mp hm).1)
  constructor
  · rw [←cnt]; exact sum_le_sum (fun m hm => (entry m hm).1)
  · have ub : signalMass s a h ≤ ∑m∈interval a h,(bit m+(1/2:ℝ)^s) :=
      sum_le_sum (fun m hm => (entry m hm).2)
    rw [sum_add_distrib,cnt,sum_const,cr,nsmul_eq_mul,div_pow,one_pow,mul_one_div] at ub
    exact ub

def signalJump (s a h : ℕ) := signalMass s (a+h) h - signalMass s a h

theorem signalJump_error (s a h : ℕ) (ha : 3≤a) :
    |signalJump s a h-(detail a h:ℝ)|≤(h:ℝ)/(2:ℝ)^s := by
  obtain ⟨l,u⟩ := signalMass_bounds s a h ha
  obtain ⟨v,w⟩ := signalMass_bounds s (a+h) h (by omega)
  simp only [signalJump,detail,Int.cast_sub,Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith only [v,u],by linarith only [l,w]⟩

def signalOrder (N : ℕ) := Nat.clog 2 ⌈192*(log N)^2⌉₊

theorem empty_forces_signal_jump {α : ℝ} (ha : 1/6<α) (ha' : α<1) :
    ∀ᶠ N : ℕ in atTop, rowPrimes N=0 →
      ∃ j a : ℕ, (a=N^2 ∨ a=N^2+N) ∧ (span N j:ℝ)≤3*(N:ℝ)^α*N ∧
        (span N j:ℝ)/(192*(log N)^2) < signalJump (signalOrder N) a (span N j) := by
  filter_upwards [empty_forces_adjacent_jump ha ha',eventually_ge_atTop (2:ℕ)] with N forced hn
  intro empty
  obtain ⟨j,a,start,size,jump⟩ := forced empty
  refine ⟨j,a,start,size,?_⟩
  have a3 : 3≤a := by rcases start with eqn|eqn <;> rw [eqn] <;> nlinarith only [hn]
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have cap : 192*(log N)^2≤(2:ℝ)^(signalOrder N) := (Nat.le_ceil _).trans (by
    have raw : ⌈192*(log N)^2⌉₊≤2^(signalOrder N) := Nat.le_pow_clog (by decide) _
    exact_mod_cast raw)
  have err := (abs_le.mp (signalJump_error (signalOrder N) a (span N j) a3)).1
  have bound := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (span N j))
    (by positivity : 0<192*(log N)^2) cap
  have mul : 2*((span N j:ℝ)/(192*(log N)^2))=(span N j:ℝ)/(96*(log N)^2) := by ring
  linarith only [err,bound,mul,jump]

#print axioms signalJump_error
#print axioms empty_forces_signal_jump
end LocalLegendre.BlockTrace.HalfHaar
