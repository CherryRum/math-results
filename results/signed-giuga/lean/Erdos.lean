import Density
import Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The definition of erdos313Solutions below is copied from
FormalConjectures/ErdosProblems/313.lean, revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53 (Formal Conjectures
Authors, 2025, Apache 2.0). No conjecture or answer is imported.
-/
namespace Erdos313

def erdos313Solutions : Set (ℕ × Finset ℕ) :=
  {(m, P) | 2 ≤ m ∧ P.Nonempty ∧ (∀ p ∈ P, p.Prime) ∧ ∑ p ∈ P, (1 : ℚ) / p = 1 - 1 / m}

end Erdos313

namespace SignedGiuga
open Giuga.Divisor Erdos313

theorem integral_iff {n : ℕ} {e : ℤ} (hs : e = 1 ∨ e = -1) (hn : n ≠ 0) :
    (∃ k : ℤ, (∑ p ∈ n.primeFactors, (1 : ℚ) / p) - (e:ℚ)/n = k) ↔ Test n e := by
  rw [← numerator_ratio hn, test_iff hs hn, ← sub_div]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  constructor
  · rintro ⟨k,hk⟩
    rw [div_eq_iff hn',mul_comm] at hk
    exact ⟨k,by exact_mod_cast hk⟩
  · rintro ⟨k,hk⟩
    refine ⟨k, ?_⟩
    rw [div_eq_iff hn',mul_comm]
    exact_mod_cast hk

/-- Recover the product of the primes without assuming that they divide m. -/
theorem erdos_product {m : ℕ} {P : Finset ℕ} (h : (m,P) ∈ erdos313Solutions) :
    (∏ p ∈ P, p) = m ∧ P = m.primeFactors ∧ numerator m + 1 = m := by
  obtain ⟨hm, _, hp, hs⟩ := h
  let d := ∏ p ∈ P, p
  have hd : 0 < d := Finset.prod_pos (fun p h => (hp p h).pos)
  have hf : d.primeFactors = P := Nat.primeFactors_prod hp
  have sq : Squarefree d := by
    have s := Nat.squarefree_prod_primeFactors d
    rw [hf] at s
    exact s
  rw [← hf, ← numerator_ratio hd.ne'] at hs
  have md : (numerator d:ℚ)*m + d = (d:ℚ)*m := by
    have hd' : (d:ℚ) ≠ 0 := by positivity
    have hm' : (m:ℚ) ≠ 0 := by positivity
    field_simp at hs
    linarith
  have eq : numerator d*m + d = d*m := by exact_mod_cast md
  have left : d ∣ m := (numerator_coprime sq).dvd_of_dvd_mul_left (by
    apply (Nat.dvd_add_iff_left (dvd_refl d)).mpr
    rw [eq]
    exact dvd_mul_right d m)
  have right : m ∣ d := by
    apply (Nat.dvd_add_iff_right (dvd_mul_left m (numerator d))).mpr
    rw [eq]
    exact dvd_mul_left m d
  have he := Nat.dvd_antisymm left right
  refine ⟨he, hf.symm.trans (congrArg Nat.primeFactors he), ?_⟩
  rw [he] at eq
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) (by rw [add_mul,one_mul,eq])

theorem erdos_test {m : ℕ} {P : Finset ℕ} (h : (m,P) ∈ erdos313Solutions) :
    Test m (-1) ∧ (m = 2 ∨ ¬ m.Prime) := by
  have eq := (erdos_product h).2.2
  have hm : 2 ≤ m := h.1
  refine ⟨(test_iff (Or.inr rfl) (by omega : m ≠ 0)).mpr ?_, ?_⟩
  · rw [show (numerator m:ℤ) - -1 = (m:ℤ) by omega]
  · by_cases hp : m.Prime
    · simp [numerator, hp.primeFactors, Nat.div_self hp.pos] at eq
      exact Or.inl (by omega)
    · exact Or.inr hp

theorem erdos_injective :
    Set.InjOn Prod.fst erdos313Solutions := by
  rintro ⟨m,P⟩ h ⟨n,Q⟩ h' he
  change m = n at he
  subst n
  rw [(erdos_product h).2.1, (erdos_product h').2.1]

/-- The only prime exception is 2. Even allowing different prime sets,
a shared divisor gives a spacing condition on the first coordinates. -/
theorem erdos_spacing {m n d : ℕ} {P Q : Finset ℕ}
    (h : (m,P) ∈ erdos313Solutions) (g : (n,Q) ∈ erdos313Solutions)
    (hd : d ∣ m) (he : d ∣ n) : (d:ℤ)^2 ∣ (m:ℤ) - n :=
  common_square (Or.inr rfl) (erdos_test h).1 (erdos_test g).1 hd he

#print axioms integral_iff
#print axioms erdos_product
#print axioms erdos_test
#print axioms erdos_injective
#print axioms erdos_spacing
end SignedGiuga
