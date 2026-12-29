module

public import Conjectures.Goldbach.LocalLegendrePolynomialTrace
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.SumTwoSquares

@[expose] public section
namespace LocalLegendre.JacobiTrace
open Finset QuarticMoment QuarticOrders Polynomial

def term (m x : ℕ) : ℤ := jacobiSym (x*((x:ℤ)^2+1)) m
def trace (m : ℕ) : ℤ := ∑ x∈range m,term m x

private noncomputable def cubic : ℤ[X] := X*(X^2+1)
private theorem cubic_term (m x : ℕ) : PolynomialTrace.term cubic m x=term m x := by
  simp [cubic,PolynomialTrace.term,term]
private theorem cubic_sum (m : ℕ) : PolynomialTrace.trace cubic m=trace m := by
  simp [PolynomialTrace.trace,trace,cubic_term]

theorem mul_trace {m n : ℕ} (mp : 0<m) (np : 0<n) (cop : m.Coprime n) :
    trace (m*n)=trace m*trace n := by
  simpa only [cubic_sum] using PolynomialTrace.mul_trace cubic mp np cop

def localSum (q e : ℕ) := ∑ x∈range q,(term q x)^e

theorem prime_power_trace (q k : ℕ) :
    trace (q^(k+1))=(q:ℤ)^k*localSum q (k+1) := by
  simpa only [cubic_sum,PolynomialTrace.localSum,cubic_term,localSum] using
    PolynomialTrace.prime_power_trace cubic q k

private theorem prime_value {q : ℕ} [Fact q.Prime] (x : ZMod q) :
    term q x.val = quadraticChar (ZMod q) (x*(x^2+1)) := by
  unfold term
  rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem prime_trace {q : ℕ} [Fact q.Prime] : trace q=excess (1:ZMod q) := by
  rw [trace,PolynomialTrace.field_sum,excess]
  apply sum_congr rfl
  intro x _
  rw [prime_value,map_mul]

private theorem local_even {q : ℕ} [Fact q.Prime] (odd : q≠2) (k : ℕ) :
    2∣localSum q (k+1) := by
  classical
  let f (x : ZMod q) : ℤ := quadraticChar (ZMod q) (x*(x^2+1))^(k+1)
  have pp : q.Prime := Fact.out
  have unit : (2:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff 2 q).not.mpr
    (fun h => odd (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left pp.ne_one))
  have sum : localSum q (k+1)=∑ x : ZMod q, f x := by
    rw [localSum,PolynomialTrace.field_sum]
    simp_rw [prime_value]; rfl
  have same (x : ZMod q) : (f (-x):ZMod 2)=(f x:ZMod 2) := by
    have sign : ((quadraticChar (ZMod q) (-1):ℤ):ZMod 2)=1 := by
      rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1:ZMod q)≠0)) with e|e <;> rw [e] <;> decide
    dsimp only [f]
    rw [show -x*((-x)^2+1)=(-1)*(x*(x^2+1)) by ring,map_mul]
    push_cast
    rw [sign,one_mul]
  rw [sum]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [Int.cast_sum]
  apply sum_involution (fun x _ => -x)
  · intro x _; rw [same]; exact (by decide : ∀ z : ZMod 2,z+z=0) _
  · intro x _ ne eq
    have x0 := (mul_eq_zero.mp (show (2:ZMod q)*x=0 by linear_combination -eq)).resolve_left unit
    exact ne (by simp [f,x0])
  · intro x _; exact neg_neg _
  · intros; apply mem_univ

/-- A composite modulus with at least two distinct primes contributes
a multiple of four. A single repeated prime either does that as well or
pushes the absolute trace to the edge of the prime range or beyond. -/
theorem composite_cases {m : ℕ} (large : 1<m) (om : Odd m) :
    2∣trace m ∧ (¬m.Prime → (4∣trace m) ∨ 4*m≤(trace m).natAbs^2) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow q e pp ep =>
    cases e with
    | zero => omega
    | succ k =>
      let _ : Fact q.Prime := ⟨pp⟩
      have odd := om.ne_two_of_dvd_nat (dvd_pow_self q (by omega : k+1≠0))
      rw [prime_power_trace]
      refine ⟨dvd_mul_of_dvd_right (local_even odd _) _,?_⟩
      intro comp
      cases k with
      | zero => exact False.elim (comp (by simpa using pp))
      | succ k =>
        by_cases z : localSum q (k+1+1)=0
        · exact Or.inl (by simp [z])
        right
        have dv := Int.natAbs_dvd_natAbs.mpr (local_even odd (k+1))
        have non : 0<(localSum q (k+1+1)).natAbs := Int.natAbs_pos.mpr z
        have two : 2≤(localSum q (k+1+1)).natAbs := Nat.le_of_dvd non dv
        have grow : q^(k+1+1)≤(q^(k+1))^2 := by
          rw [←pow_mul]; exact Nat.pow_le_pow_right pp.pos (by omega)
        rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,mul_pow]
        exact (Nat.mul_le_mul (Nat.pow_le_pow_left two 2) grow).trans_eq (Nat.mul_comm ..)
  | coprime a b ha hb cop ia ib =>
    have odds := Nat.odd_mul.mp om
    obtain ⟨x,hx⟩ := (ia ha odds.1).1
    obtain ⟨y,hy⟩ := (ib hb odds.2).1
    rw [mul_trace (by omega) (by omega) cop,hx,hy]
    exact ⟨⟨2*x*y,by ring⟩,fun _ => Or.inl ⟨x*y,by ring⟩⟩

private theorem prime_odd_leg {p : ℕ} (pp : p.Prime) (pm : p%4=1) :
    ∃ n h : ℕ, 0<n ∧ Odd h ∧ n^2+h^2=p := by
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨a,b,form⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have both (u v : ℕ) (eq : u^2+v^2=p) : 0<u := by
    by_contra! z
    have : v^2=p := by simpa [show u=0 by omega] using eq
    exact Nat.Prime.not_prime_pow (by decide : 2≤2) (this ▸ pp)
  by_cases h : Odd b
  · exact ⟨a,b,both a b form,h,form⟩
  · have v : Odd a := by
      rw [Nat.odd_iff] at *
      have f : (a:ℤ)^2+(b:ℤ)^2=p := by exact_mod_cast form
      have := Int.sq_emod_four (a:ℤ)
      have := Int.sq_emod_four (b:ℤ)
      omega
    exact ⟨b,a,both b a ((Nat.add_comm ..).trans form),v,(Nat.add_comm ..).trans form⟩

/-- A fixed cubic character transform detects every prime congruent to
one modulo four without factoring the candidate or a proposed curve order. -/
theorem prime_iff {m : ℕ} (large : 1<m) (res : m%4=1) :
    m.Prime ↔ (trace m).natAbs%4=2 ∧ (trace m).natAbs^2<4*m := by
  constructor
  · intro pp
    let _ : Fact m.Prime := ⟨pp⟩
    obtain ⟨n,h,np,oh,form⟩ := prime_odd_leg pp res
    rw [prime_trace,fixed_trace (by omega) form oh]
    obtain ⟨k,hk⟩ := oh
    exact ⟨by omega,by nlinarith only [form,Nat.pow_pos np (n:=2)]⟩
  · rintro ⟨par,short⟩
    by_contra bad
    rcases (composite_cases large (Nat.odd_iff.mpr (by omega))).2 bad with dv|big
    · have h := Int.natAbs_dvd_natAbs.mpr dv
      change 4∣(trace m).natAbs at h
      omega
    · omega

/-- For a positive even leg and an odd leg, testing a single exact
amplitude works even if the two legs share a prime factor. -/
theorem exact_leg {n h : ℕ} (np : 0<n) (en : Even n) (oh : Odd h) :
    (n^2+h^2).Prime ↔ (trace (n^2+h^2)).natAbs=2*h := by
  have res : (n^2+h^2)%4=1 := by
    obtain ⟨u,hu⟩ := en
    obtain ⟨v,hv⟩ := oh
    rw [hu,hv]; ring_nf; omega
  have large : 1<n^2+h^2 := by have := oh.pos; nlinarith only [Nat.pow_pos np (n:=2),Nat.pow_pos this (n:=2)]
  constructor
  · intro pp
    let _ : Fact (n^2+h^2).Prime := ⟨pp⟩
    rw [prime_trace]
    exact fixed_trace (by omega) rfl oh
  · intro hit
    apply (prime_iff large res).mpr
    rw [hit]
    obtain ⟨v,hv⟩ := oh
    exact ⟨by omega,by nlinarith only [Nat.pow_pos np (n:=2)]⟩

#print axioms prime_iff
#print axioms exact_leg
#print axioms prime_power_trace
#print axioms mul_trace
end LocalLegendre.JacobiTrace
