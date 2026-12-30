import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.ModEq

/-!
The signed cofactor congruences imply squarefreeness. For each divisor
`d`, the numerator of the sum of the prime reciprocals of `d` determines
the residue of the complementary divisor modulo `d`.
-/

namespace Giuga.Divisor

def Test (n : ℕ) (e : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → ((n / p : ℕ) : ℤ) ≡ e [ZMOD (p : ℤ)]

def numerator (d : ℕ) : ℕ :=
  ∑ p ∈ d.primeFactors, d / p

theorem squarefree {n : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1) (hn : Test n e) :
    Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  have hd := (dvd_mul_right p p).trans hpp
  have he' : (p : ℤ) ∣ e := (hn p hp hd).dvd_iff.mp
    (Int.natCast_dvd_natCast.mpr ((Nat.dvd_div_iff_mul_dvd hd).mpr hpp))
  apply hp.not_dvd_one
  have := Int.natCast_dvd.mp he'
  rcases he with rfl | rfl <;> simpa using this

/-- All summands except the one indexed by `p` are multiples of `p`. -/
theorem numerator_mod {d p : ℕ} (hp : p.Prime) (hd : p ∣ d) (hd0 : d ≠ 0) :
    numerator d ≡ d / p [MOD p] := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, hd0⟩
  have hsum : p ∣ ∑ q ∈ d.primeFactors.erase p, d / q := by
    refine Finset.dvd_sum fun q hq => ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    have hq' := Nat.prime_of_mem_primeFactors hmem
    have hqdiv := Nat.dvd_of_mem_primeFactors hmem
    have hmul : p ∣ q * (d / q) := by rw [Nat.mul_div_cancel' hqdiv]; exact hd
    exact (hp.dvd_mul.mp hmul).resolve_left (fun h => hne ((hq'.dvd_iff_eq hp.ne_one).mp h))
  unfold numerator
  rw [← Finset.sum_erase_add _ _ hm]
  simpa only [zero_add] using
    (Nat.modEq_zero_iff_dvd.mpr hsum).add (Nat.ModEq.refl (d / p))

theorem numerator_coprime {d : ℕ} (hs : Squarefree d) :
    d.Coprime (numerator d) := by
  apply Nat.coprime_of_dvd
  intro p hp hd hdnum
  have h := ((numerator_mod hp hd hs.ne_zero).dvd_iff (dvd_refl p)).mp hdnum
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp)
    ((Nat.dvd_div_iff_mul_dvd hd).mp h)

private theorem combine {d : ℕ} {a b : ℤ} (hs : Squarefree d)
    (h : ∀ p ∈ d.primeFactors, a ≡ b [ZMOD (p : ℤ)]) :
    a ≡ b [ZMOD (d : ℤ)] := by
  apply Int.modEq_iff_dvd.mpr
  apply Int.natCast_dvd.mpr
  by_cases hz : (b - a).natAbs = 0
  · rw [hz]
    exact dvd_zero _
  rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hz]
  intro p hp
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, Int.natCast_dvd.mp (h p hp).dvd, hz⟩

/-- The residue only depends on the sign and the chosen divisor. -/
theorem residue {n d : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1) (hn : Test n e)
    (hd : d ∣ n) :
    (numerator d : ℤ) * ((n / d : ℕ) : ℤ) ≡ e [ZMOD (d : ℤ)] := by
  have hs := Squarefree.squarefree_of_dvd hd (squarefree he hn)
  apply combine hs
  intro p hp
  obtain ⟨hprime, hdiv, hne⟩ := Nat.mem_primeFactors.mp hp
  have h := (numerator_mod hprime hdiv hne).mul_right (n / d)
  have hid : d / p * (n / d) = n / p := by
    rw [mul_comm, ← Nat.mul_div_assoc _ hdiv, Nat.div_mul_cancel hd]
  rw [hid] at h
  rw [← Int.natCast_mul]
  exact (Int.natCast_modEq_iff.mpr h).trans (hn p hprime (hdiv.trans hd))

/-- The reciprocal sum, after subtracting `e / n`, is integral. -/
theorem numerator_dvd {n : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1) (hn : Test n e) :
    (n : ℤ) ∣ (numerator n : ℤ) - e := by
  have h := residue he hn (dvd_refl n)
  rw [Nat.div_self (Nat.pos_of_ne_zero (squarefree he hn).ne_zero), Int.natCast_one,
    mul_one] at h
  exact h.symm.dvd

theorem cofactor_unique {n m d : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1)
    (hn : Test n e) (hm : Test m e) (hdn : d ∣ n) (hdm : d ∣ m) :
    n / d ≡ m / d [MOD d] := by
  have hc := numerator_coprime (Squarefree.squarefree_of_dvd hdn (squarefree he hn))
  have h := (residue he hn hdn).trans (residue he hm hdm).symm
  rw [← Int.natCast_mul, ← Int.natCast_mul] at h
  exact Nat.ModEq.cancel_left_of_coprime hc (Int.natCast_modEq_iff.mp h)

/-- Two valid integers with a common divisor `d` coincide modulo `d²`. -/
theorem common_square {n m d : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1)
    (hn : Test n e) (hm : Test m e) (hdn : d ∣ n) (hdm : d ∣ m) :
    (d : ℤ) ^ 2 ∣ (n : ℤ) - (m : ℤ) := by
  have h := Int.natCast_modEq_iff.mpr (cofactor_unique he hn hm hdn hdm)
  have h' := h.mul_left' (c := (d : ℤ))
  rw [← Int.natCast_mul d (n / d), ← Int.natCast_mul d (m / d), Nat.mul_div_cancel' hdn,
    Nat.mul_div_cancel' hdm] at h'
  rw [pow_two]
  exact h'.symm.dvd

#print axioms squarefree
#print axioms numerator_mod
#print axioms numerator_coprime
#print axioms residue
#print axioms numerator_dvd
#print axioms cofactor_unique
#print axioms common_square

end Giuga.Divisor
