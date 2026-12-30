import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Exact denominators and separation of reciprocal prime-divisor sums.
Only the set of prime divisors matters, so uniqueness is stated for
squarefree representatives.
-/

namespace ReciprocalLaw
open Finset

def S (k n : ℕ) : ℚ := ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) ^ k

def numerator (k d : ℕ) : ℕ := ∑ p ∈ d.primeFactors, (d / p) ^ k

theorem S_mul {k a b : ℕ} (h : Squarefree (a * b)) :
    S k (a * b) = S k a + S k b := by
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp h.ne_zero
  unfold S
  rw [Nat.primeFactors_mul ha hb, sum_union (Nat.coprime_of_squarefree_mul h).disjoint_primeFactors]

theorem numerator_ratio {k d : ℕ} (hd : d ≠ 0) :
    (numerator k d : ℚ) / (d : ℚ) ^ k = S k d := by
  unfold numerator S
  rw [Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun p hp => ?_
  have hdiv := Nat.dvd_of_mem_primeFactors hp
  have hp0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [Nat.cast_pow, div_eq_div_iff (pow_ne_zero k (Nat.cast_ne_zero.mpr hd))
    (pow_ne_zero k (Nat.cast_ne_zero.mpr hp0)), one_mul, ← mul_pow, ← Nat.cast_mul,
    Nat.div_mul_cancel hdiv]

/-- For each prime divisor p, only the p-summand is nonzero modulo p. -/
theorem numerator_coprime {k d : ℕ} (hk : 0 < k) (hs : Squarefree d) :
    (d ^ k).Coprime (numerator k d) := by
  apply Nat.Coprime.pow_left
  apply Nat.coprime_of_dvd
  intro p hp hd hdnum
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, hs.ne_zero⟩
  have hsum : p ∣ ∑ q ∈ d.primeFactors.erase p, (d / q) ^ k := by
    refine Finset.dvd_sum fun q hq => ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    have hq' := Nat.prime_of_mem_primeFactors hmem
    have hqdiv := Nat.dvd_of_mem_primeFactors hmem
    have hmul : p ∣ q * (d / q) := by rw [Nat.mul_div_cancel' hqdiv]; exact hd
    exact dvd_pow ((hp.dvd_mul.mp hmul).resolve_left
      (fun h => hne ((hq'.dvd_iff_eq hp.ne_one).mp h))) hk.ne'
  unfold numerator at hdnum
  rw [← Finset.sum_erase_add _ _ hm] at hdnum
  have h := hp.dvd_of_dvd_pow ((Nat.dvd_add_right hsum).mp hdnum)
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) ((Nat.dvd_div_iff_mul_dvd hd).mp h)

/-- The denominator is exact, including when d = 1. -/
theorem S_den {k d : ℕ} (hk : 0 < k) (hs : Squarefree d) :
    (S k d).den = d ^ k := by
  have h0 := hs.ne_zero
  have h := Rat.den_div_eq_of_coprime (a := (numerator k d : ℤ)) (b := (↑(d ^ k : ℕ) : ℤ))
    (by positivity) (by simpa using (numerator_coprime hk hs).symm)
  rw [← numerator_ratio h0]
  apply Int.ofNat_inj.mp
  simpa using h

theorem S_num {k d : ℕ} (hk : 0 < k) (hs : Squarefree d) :
    (S k d).num = (numerator k d : ℤ) := by
  have h0 := hs.ne_zero
  have h := Rat.num_div_eq_of_coprime (a := (numerator k d : ℤ)) (b := (↑(d ^ k : ℕ) : ℤ))
    (by positivity) (by simpa using (numerator_coprime hk hs).symm)
  rw [← numerator_ratio h0]
  simpa using h

theorem S_injective {k u v : ℕ} (hk : 0 < k) (hu : Squarefree u) (hv : Squarefree v)
    (h : S k u = S k v) : u = v := by
  apply Nat.pow_left_injective hk.ne'
  change u ^ k = v ^ k
  rw [← S_den hk hu, ← S_den hk hv, h]

theorem separation {k u v : ℕ} (hk : 0 < k) (hu : Squarefree u) (hv : Squarefree v)
    (hne : u ≠ v) : 1 / ((u : ℚ) * v) ^ k ≤ |S k u - S k v| := by
  have hu' := hu.ne_zero
  have hv' := hv.ne_zero
  have hpos : 0 < ((u : ℚ) * v) ^ k := by positivity
  let z : ℤ := (numerator k u : ℤ) * (v : ℤ) ^ k - (numerator k v : ℤ) * (u : ℤ) ^ k
  have eq : (S k u - S k v) * ((u : ℚ) * v) ^ k = (z : ℚ) := by
    unfold z
    rw [← numerator_ratio hu', ← numerator_ratio hv', mul_pow]
    push_cast
    field_simp
  have hz : z ≠ 0 := by
    have hx : S k u ≠ S k v := fun h => hne (S_injective hk hu hv h)
    have := mul_ne_zero (sub_ne_zero.mpr hx) hpos.ne'
    rw [eq] at this
    exact_mod_cast this
  refine (div_le_iff₀ hpos).mpr ?_
  rw [← abs_of_pos hpos, ← abs_mul, eq]
  exact_mod_cast Int.one_le_abs hz

theorem S_sub_mul {k C u v : ℕ} (hu : Squarefree (C * u)) (hv : Squarefree (C * v)) :
    S k (C * u) - S k (C * v) = S k u - S k v := by
  rw [S_mul hu, S_mul hv, add_sub_add_left_eq_sub]

/-- The common cofactor does not lower the separation bound. -/
theorem separation_mul {k C u v : ℕ} (hk : 0 < k) (hu : Squarefree (C * u))
    (hv : Squarefree (C * v)) (hne : u ≠ v) :
    1 / ((u : ℚ) * v) ^ k ≤ |S k (C * u) - S k (C * v)| := by
  rw [S_sub_mul hu hv]
  exact separation hk (hu.squarefree_of_dvd (dvd_mul_left u C))
    (hv.squarefree_of_dvd (dvd_mul_left v C)) hne

theorem unique_factor {k C u v : ℕ} (hk : 0 < k) (hu : Squarefree (C * u))
    (hv : Squarefree (C * v)) (h : |S k (C * u) - S k (C * v)| < 1 / ((u : ℚ) * v) ^ k) :
    u = v := by
  by_contra hne
  exact h.not_ge (separation_mul hk hu hv hne)

/-- This form applies to intervals with arbitrary real endpoints and a real cutoff Y. -/
theorem unique_in_interval {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {k C u v : ℕ} {Y a b : F} (hk : 0 < k) (hu : Squarefree (C * u))
    (hv : Squarefree (C * v)) (huY : (u : F) ≤ Y) (hvY : (v : F) ≤ Y)
    (hlen : b - a < 1 / Y ^ (2 * k))
    (iu : (S k (C * u) : F) ∈ Set.Icc a b) (iv : (S k (C * v) : F) ∈ Set.Icc a b) :
    u = v := by
  have hu0 := (mul_ne_zero_iff.mp hu.ne_zero).2
  have hv0 := (mul_ne_zero_iff.mp hv.ne_zero).2
  have hY : 0 ≤ Y := (Nat.cast_nonneg u).trans huY
  have hmul : (u : F) * v ≤ Y ^ 2 := by
    rw [sq]
    exact mul_le_mul huY hvY (Nat.cast_nonneg v) hY
  have hpow : ((u : F) * v) ^ k ≤ Y ^ (2 * k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hmul k
  have hdist : |(S k (C * u) : F) - (S k (C * v) : F)| ≤ b - a :=
    abs_sub_le_iff.mpr ⟨sub_le_sub iu.2 iv.1, sub_le_sub iv.2 iu.1⟩
  apply unique_factor hk hu hv
  apply (Rat.cast_lt (K := F)).mp
  rw [Rat.cast_abs, Rat.cast_sub]
  have cpow (q : ℚ) : ((q ^ k : ℚ) : F) = (q : F) ^ k := map_pow (Rat.castHom F) q k
  rw [Rat.cast_div, cpow]
  push_cast
  exact (hdist.trans_lt hlen).trans_le (one_div_le_one_div_of_le (by positivity) hpow)

end ReciprocalLaw
