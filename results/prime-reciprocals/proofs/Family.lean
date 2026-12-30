import Spacing

namespace Weighted
open Giuga.Divisor SignedGiuga Finset

theorem prime_part {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) (hx : ¬p ∣ d) :
    S (d*p) = S d + 1/(p:ℚ) := by
  unfold S
  have hj : Disjoint d.primeFactors p.primeFactors :=
    (Nat.disjoint_primeFactors hd hp.ne_zero).mpr (hp.coprime_iff_not_dvd.mpr hx).symm
  rw [Nat.primeFactors_mul hd hp.ne_zero, sum_union hj, hp.primeFactors, sum_singleton]

theorem trivial_level {b d : ℕ} (hd : d ≠ 0) :
    (∃ k : ℤ, (b:ℚ)*S d = k) ↔ ∀ p ∈ d.primeFactors, p ∣ b := by
  constructor
  · rintro ⟨k,hk⟩ p hp
    have hg : Good b 0 d := ⟨k, by simp [hk]⟩
    have eq := denominator hd hg
    rw [Int.natAbs_zero, Nat.gcd_zero_right] at eq
    have v : active b d = 1 := mul_left_cancel₀ hd (eq.symm.trans (mul_one d).symm)
    by_contra h
    have m : p ∈ (active b d).primeFactors := by rw [prime_support]; exact mem_filter.mpr ⟨hp,h⟩
    rw [v,Nat.primeFactors_one] at m
    exact notMem_empty _ m
  · intro h
    have hu : (d.primeFactors.filter fun p => ¬ p ∣ b) = ∅ := by
      ext p
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun v => v.2 (h _ v.1)
    obtain ⟨r,hr⟩ := remove_primes b d
    have ha : active b d = 1 := by rw [active,hu,prod_empty]
    refine ⟨r, ?_⟩
    simpa [ha,S] using hr

theorem resonant_iff {b d q : ℕ} (hd : d ≠ 0) (hq : q.Prime) (hx : ¬q ∣ d) :
    Good b ((b:ℤ)*d) (d*q) ↔ ∀ p ∈ d.primeFactors, p ∣ b := by
  rw [← trivial_level hd,Good,prime_part hq hd hx]
  have h₁ : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h₂ : (q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have ee : (b:ℚ)*(S d + 1/q) - ((b:ℤ)*d:ℤ)/(d*q:ℕ) = (b:ℚ)*S d := by
    push_cast
    field_simp
    ring
  rw [ee]

/-- For a fixed cofactor, one sufficiently large prime is equivalent
to an unbounded family, with an explicit test on the coefficients. -/
theorem one_iff {b d q : ℕ} {h : ℤ} (hd : d ≠ 0) (hq : q.Prime)
    (hl : d < q) (ht : ((b:ℤ)*d-h).natAbs < q) :
    Good b h (d*q) ↔ h = (b:ℤ)*d ∧ ∀ p ∈ d.primeFactors, p ∣ b := by
  have hx : ¬q ∣ d := fun t => hl.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) t)
  have r := resonant_iff (b:=b) hd hq hx
  constructor
  · intro g
    have ha := at_p hq hd (by rwa [mul_comm] : Good b h (q*d))
    have h0 : (b:ℤ)*d-h = 0 := by
      by_contra hne
      exact ht.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne))
        (Int.natCast_dvd.mp ha))
    have eq := (sub_eq_zero.mp h0).symm
    exact ⟨eq, r.mp (eq ▸ g)⟩
  · rintro ⟨rfl,u⟩
    exact r.mpr u

theorem unbounded_iff {b d : ℕ} {h : ℤ} (hd : d ≠ 0) :
    (∀ L : ℕ, ∃ q : ℕ, q.Prime ∧ L < q ∧ Good b h (d*q)) ↔
      h = (b:ℤ)*d ∧ ∀ p ∈ d.primeFactors, p ∣ b := by
  constructor
  · intro e
    obtain ⟨q,hq,hl,hg⟩ := e (d+((b:ℤ)*d-h).natAbs)
    exact (one_iff hd hq (by omega) (by omega)).mp hg
  · intro e L
    obtain ⟨q,hl,hq⟩ := Nat.exists_infinite_primes (L+d+((b:ℤ)*d-h).natAbs+1)
    exact ⟨q,hq,by omega,(one_iff hd hq (by omega) (by omega)).mpr e⟩

/-- For b = 1 the only such progression is the trivial family of primes. -/
theorem unit_case {d : ℕ} {h : ℤ} (hd : d ≠ 0) :
    (∀ L : ℕ, ∃ q : ℕ, q.Prime ∧ L < q ∧ Good 1 h (d*q)) ↔ h = 1 ∧ d = 1 := by
  rw [unbounded_iff hd]
  constructor
  · rintro ⟨e,u⟩
    have v : d = 1 := by
      by_contra ne
      obtain ⟨p,hp,hu⟩ := Nat.exists_prime_and_dvd ne
      exact hp.not_dvd_one (u p (Nat.mem_primeFactors.mpr ⟨hp,hu,hd⟩))
    simp_all
  · rintro ⟨rfl,rfl⟩
    simp

#print axioms one_iff
#print axioms unbounded_iff
#print axioms unit_case
end Weighted
