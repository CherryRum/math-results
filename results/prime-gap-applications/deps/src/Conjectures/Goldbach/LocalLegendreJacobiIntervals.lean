module

public import Conjectures.Goldbach.LocalLegendreTwoHoles
public import Conjectures.Goldbach.LocalLegendreGaussianTangent

@[expose] public section
namespace LocalLegendre.JacobiIntervals
open GaussianTangent TwoHoles Finset

private theorem clean_term {m : ℕ} (large : 1<m) (cop : m.Coprime 6) (clean : ¬ProperPower m) :
    (signal m : ZMod 4)=if m.Prime then 2 else 0 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow q e pp ep =>
    cases e with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        simp only [zero_add,pow_one] at *
        rw [ite_eq_left pp,(prime_iff large cop).mp pp]
        decide
      | succ k => exact False.elim (clean ⟨q,k+1+1,pp.two_le,by omega,rfl⟩)
  | coprime a b ha hb rel _ _ =>
    obtain ⟨u,hu⟩ := (classify ha (cop.coprime_dvd_left (dvd_mul_right a b))).1
    obtain ⟨v,hv⟩ := (classify hb (cop.coprime_dvd_left (dvd_mul_left b a))).1
    rw [ite_eq_right (Nat.not_prime_mul (by omega) (by omega))]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr
    have prod : signal (a*b)=signal a*signal b := by
      simpa only [TwoHoles.trace_holes] using PolynomialTrace.mul_trace TwoHoles.holes
        (by omega : 0<a) (by omega : 0<b) rel
    exact ⟨u*v,by rw [prod,hu,hv]; ring⟩

/-- A signed linear sum on any selected set, with powers removed, counts
its primes modulo two. The set need not lie in a fixed residue class mod 4. -/
theorem parity (S : Finset ℕ) (domain : ∀ m∈S, 1<m ∧ m.Coprime 6 ∧ ¬ProperPower m) :
    ∑ m∈S,(signal m : ZMod 4)=2*(S.filter Nat.Prime).card := by
  classical
  calc
    _ = ∑ m∈S, if m.Prime then (2:ZMod 4) else 0 := sum_congr rfl (fun m h =>
      clean_term (domain m h).1 (domain m h).2.1 (domain m h).2.2)
    _ = _ := by rw [←sum_filter]; simp [mul_comm]

/-- Counting hits of the exact amplitude costs no power correction. -/
theorem exact_count (S : Finset ℕ) (domain : ∀ m∈S, 1<m ∧ m.Coprime 6) :
    (S.filter (fun m => signal m= -2)).card=(S.filter Nat.Prime).card := by
  congr 1
  ext m
  simp only [mem_filter]
  exact and_congr_right (fun h => (prime_iff (domain m h).1 (domain m h).2).symm)

def row (n : ℕ) := (Ioo (n^2) ((n+1)^2)).filter (·.Coprime 6)

private theorem row_large {n m : ℕ} (n2 : 2≤n) (h : m∈row n) : 3<m := by
  have bounds := mem_Ioo.mp (mem_filter.mp h).1
  nlinarith only [bounds.1,n2,sq_nonneg (n-2:ℤ)]

private theorem prime_in_row {n m : ℕ} (n2 : 2≤n) (h : n^2 < m) (p : m.Prime) : m.Coprime 6 := by
  apply p.coprime_iff_not_dvd.mpr
  intro d
  have big : 3<m := by nlinarith only [h,n2,sq_nonneg (n-2:ℤ)]
  rcases p.dvd_mul.mp (show m∣2*3 from d) with a|a
  · have := Nat.le_of_dvd (by decide : 0<2) a; omega
  · have := Nat.le_of_dvd (by decide : 0<3) a; omega

/-- Every prime in the open consecutive-square interval is detected. -/
theorem row_count {n : ℕ} (n2 : 2≤n) :
    ((row n).filter (fun m => signal m= -2)).card=
      ((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card := by
  rw [exact_count (row n) (fun m h => ⟨by have := row_large n2 h; omega,(mem_filter.mp h).2⟩)]
  congr 1
  ext m
  simp [row, and_assoc]
  grind [prime_in_row]

/-- Only a bounded number of row entries need to be removed for the
linear parity test; an even prime count can still give zero. -/
theorem row_parity {n k : ℕ} (n2 : 2≤n) (size : (n+1)^2≤2^k) :
    ∃ D⊆row n, D.card≤k.primeCounting ∧
      (∀ m∈row n, m∈D ↔ ProperPower m) ∧
      ∑ m∈row n \ D,(signal m : ZMod 4)=2*((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card := by
  classical
  let D := (row n).filter ProperPower
  have clean (m : ℕ) (hm : m∈row n \ D) : 1<m ∧ m.Coprime 6 ∧ ¬ProperPower m := by
    obtain ⟨hr,no⟩ := mem_sdiff.mp hm
    exact ⟨by have := row_large n2 hr; omega,(mem_filter.mp hr).2,fun e => no (mem_filter.mpr ⟨hr,e⟩)⟩
  have keep : ((row n \ D).filter Nat.Prime)=(Ioo (n^2) ((n+1)^2)).filter Nat.Prime := by
    ext m
    constructor
    · intro h
      obtain ⟨hd,p⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hd).1).1,p⟩
    · intro h
      obtain ⟨hr,p⟩ := mem_filter.mp h
      have inRow : m∈row n := mem_filter.mpr ⟨hr,prime_in_row n2 (mem_Ioo.mp hr).1 p⟩
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨inRow,?_⟩,p⟩
      intro hd
      obtain ⟨a,e,_,ee,eq⟩ := (mem_filter.mp hd).2
      exact Nat.Prime.not_prime_pow ee (eq ▸ p)
  refine ⟨D,filter_subset ..,power_budget D size ?_,fun m hr => by simp [D,hr],?_⟩
  · intro m h
    obtain ⟨hr,power⟩ := mem_filter.mp h
    exact ⟨(mem_Ioo.mp (mem_filter.mp hr).1).1,(mem_Ioo.mp (mem_filter.mp hr).1).2,power⟩
  · rw [parity _ clean,keep]

#print axioms row_parity
#print axioms row_count
end LocalLegendre.JacobiIntervals
