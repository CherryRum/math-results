import Threshold

/-! Reduced rational targets for sums over the distinct prime divisors. -/
namespace RationalTarget
open Finset SignedGiuga Giuga.Divisor

/-- For a squarefree support the sum has precisely that denominator. -/
theorem reduced_iff {a b D : ℕ} (hb : 0 < b) (hc : a.Coprime b) (hs : Squarefree D) :
    (a:ℚ) / b = S D ↔ b = D ∧ a = numerator D := by
  unfold S
  rw [← numerator_ratio hs.ne_zero]
  constructor
  · intro eq
    have bp : (b:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have dp : (D:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne_zero
    have e : a * D = numerator D * b := by
      exact_mod_cast (div_eq_div_iff bp dp).mp eq
    have hv : b ∣ D := hc.symm.dvd_of_dvd_mul_left (e.symm ▸ dvd_mul_left b (numerator D))
    have hu : D ∣ b := (numerator_coprime hs).dvd_of_dvd_mul_left (e ▸ dvd_mul_left D a)
    have he := Nat.dvd_antisymm hv hu
    rw [he] at e
    exact ⟨he,mul_right_cancel₀ hs.ne_zero e⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- A reduced target can be attained by a squarefree divisor only at b. -/
theorem divisor_target_iff {a b n : ℕ} (hb : 0 < b) (hc : a.Coprime b) :
    (∃ D : ℕ, Squarefree D ∧ D ∣ n ∧ (a:ℚ) / b = S D) ↔
      Squarefree b ∧ a = numerator b ∧ b ∣ n := by
  constructor
  · rintro ⟨D,hs,hd,eq⟩
    obtain ⟨rfl,ha⟩ := (reduced_iff hb hc hs).mp eq
    exact ⟨hs,ha,hd⟩
  · rintro ⟨hs,ha,hd⟩
    exact ⟨b,hs,hd,(reduced_iff hb hc hs).mpr ⟨rfl,ha⟩⟩

/-- Remove from n every occurrence of every prime of the target denominator. -/
theorem split_active {b n : ℕ} (hs : Squarefree b) (hn : 0 < n) (hd : b ∣ n) :
    S n = S b + S (Weighted.active b n) := by
  have support : (n.primeFactors.filter (fun p => p ∣ b)) = b.primeFactors := by
    ext p
    rw [mem_filter, Nat.mem_primeFactors, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.1,h.2,hs.ne_zero⟩,
      fun h => ⟨⟨h.1,h.2.1.trans hd,hn.ne'⟩,h.2.1⟩⟩
  unfold S
  rw [Weighted.prime_support,
    ← sum_filter_add_sum_filter_not n.primeFactors (fun p => p ∣ b) (fun p => (1:ℚ) / p),
    support]

#print axioms reduced_iff
#print axioms divisor_target_iff
#print axioms split_active
end RationalTarget
