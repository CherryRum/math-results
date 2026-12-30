import ReciprocalBase
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Weighted sums of prime reciprocals. All prime factors are distinct
in the sum, even when the integer being tested has repeated factors. -/
namespace Weighted
open Finset Giuga.Divisor SignedGiuga

def Good (b : ℕ) (h : ℤ) (n : ℕ) : Prop :=
  ∃ k : ℤ, (b:ℚ) * S n - (h:ℚ)/n = k

def active (b n : ℕ) : ℕ := ∏ p ∈ n.primeFactors with ¬ p ∣ b, p

theorem prime_support (b n : ℕ) :
    (active b n).primeFactors = n.primeFactors.filter fun p => ¬ p ∣ b :=
  Nat.primeFactors_prod (fun _p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)

theorem support_sq (b n : ℕ) : Squarefree (active b n) :=
  (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))

theorem support_div (b n : ℕ) : active b n ∣ n :=
  (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

theorem support_coprime (b n : ℕ) : (active b n).Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp hd
  have h := Nat.mem_primeFactors.mpr ⟨hp,hd,(support_sq b n).ne_zero⟩
  rw [prime_support] at h
  exact (mem_filter.mp h).2

/-- The discarded primes contribute an integer. -/
theorem remove_primes (b n : ℕ) :
    ∃ r : ℕ, (b:ℚ) * S n = (b:ℚ)*S (active b n) + r := by
  refine ⟨∑ p ∈ n.primeFactors with p ∣ b, b/p, ?_⟩
  unfold S
  rw [prime_support, ← sum_filter_add_sum_filter_not n.primeFactors (fun p => p ∣ b) (fun p => (1:ℚ) / p),
    mul_add, add_comm, Nat.cast_sum]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hm,hb⟩ := mem_filter.mp hp
  rw [Nat.cast_div hb (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hm).ne_zero)]
  ring

theorem good_iff {b n : ℕ} {h : ℤ} (hn : n ≠ 0) :
    Good b h n ↔ (n:ℤ) ∣ (↑(b*numerator n):ℤ) - h := by
  unfold Good S
  rw [← numerator_ratio hn]
  have hq : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k, ?_⟩
    have e : (b:ℚ)*numerator n - h = n * (k:ℚ) := by
      field_simp at hk
      linarith
    exact_mod_cast e
  · rintro ⟨k,hk⟩
    refine ⟨k, ?_⟩
    have e : (b:ℚ)*numerator n - h = n * (k:ℚ) := by exact_mod_cast hk
    field_simp
    linarith

/-- The reduced denominator is the product of primes not dividing b. -/
theorem split {b n d : ℕ} {h : ℤ} (hn : n ≠ 0) (hd : n = d * active b n) :
    Good b h n ↔ ∃ t : ℤ, h = (d:ℤ)*t ∧ Good b t (active b n) := by
  have dp : d ≠ 0 := (mul_ne_zero_iff.mp (hd ▸ hn : d * active b n ≠ 0)).1
  obtain ⟨r,hr⟩ := remove_primes b n
  have eq : (n:ℚ) = d*(active b n:ℚ) := by exact_mod_cast hd
  have u0 := (support_sq b n).ne_zero
  have du : (active b n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u0
  have dd : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr dp
  constructor
  · rintro ⟨k,hk⟩
    rw [hr,eq, show S (active b n) = _ from (numerator_ratio u0).symm] at hk
    let t : ℤ := (b:ℤ)*numerator (active b n) - (k-r)*(active b n:ℤ)
    refine ⟨t, ?_, k-r, ?_⟩
    · have hq : (h:ℚ) = (d:ℚ)*((b:ℚ)*numerator (active b n) - (k-r)*(active b n:ℚ)) := by
        field_simp at hk
        linarith
      unfold t
      exact_mod_cast hq
    · unfold t S
      rw [← numerator_ratio u0]
      push_cast
      field_simp
      ring
  · rintro ⟨t,rfl,k,hk⟩
    refine ⟨k+r, ?_⟩
    rw [hr,eq]
    push_cast
    rw [mul_div_mul_left _ _ dd]
    linarith

theorem scalar_coprime {b n : ℕ} {h : ℤ} (hg : Good b h n)
    (sq : Squarefree n) (hb : n.Coprime b) : n.Coprime h.natAbs := by
  have v := (good_iff sq.ne_zero).mp hg
  apply Nat.coprime_of_dvd
  intro p hp hd he
  have hp' := Int.natCast_dvd.mpr he
  have hu := (Int.natCast_dvd_natCast.mpr hd).trans v
  have hm := Int.natCast_dvd_natCast.mp ((dvd_sub_left hp').mp hu)
  exact hp.not_dvd_one (((hb.mul_right (numerator_coprime sq)).of_dvd_left hd).gcd_eq_one ▸
    (Nat.dvd_gcd (dvd_refl p) hm) : p ∣ 1)

theorem denominator {b n : ℕ} {h : ℤ} (hn : n ≠ 0) (hg : Good b h n) :
    n = Nat.gcd n h.natAbs * active b n := by
  obtain ⟨d,hd⟩ := support_div b n
  rw [mul_comm] at hd
  obtain ⟨t,he,g⟩ := (split (b:=b) hn hd).mp hg
  have hc := scalar_coprime g (support_sq b n) (support_coprime b n)
  have hgd : Nat.gcd n h.natAbs = d := by
    rw [he,Int.natAbs_mul,Int.natAbs_natCast]
    conv_lhs => lhs; rw [hd]
    rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
  exact hd.trans (by rw [hgd])

#print axioms denominator
end Weighted
