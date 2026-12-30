import Separation
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! If P is squarefree, a selected set of prime factors with product n
has Bernoulli probability φ(P/n)/P. Use integer weights throughout. -/
namespace ReciprocalLaw
open Finset

def mass (P n : ℕ) := (P/n).totient

theorem total (P : ℕ) : ∑ n ∈ P.divisors, mass P n = P := by
  unfold mass
  rw [Nat.sum_div_divisors P Nat.totient, Nat.sum_totient]

theorem mass_formula {P n : ℕ} (hs : Squarefree P) (hd : n ∣ P) :
    mass P n * n.totient = P.totient := by
  have h := Nat.div_mul_cancel hd
  have sq : Squarefree (P/n*n) := by rwa [h]
  rw [mass, ← Nat.totient_mul (Nat.coprime_of_squarefree_mul sq), h]

theorem erase_weight {P C W : ℕ} (hs : Squarefree P) (hd : C*W ∣ P) :
    mass P C = mass P (C*W) * W.totient := by
  have hsq := hs.squarefree_of_dvd hd
  have hc := (mul_ne_zero_iff.mp hsq.ne_zero).1
  apply mul_right_cancel₀ (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hc)).ne'
  rw [mass_formula hs ((dvd_mul_right C W).trans hd), mul_assoc, mul_comm W.totient,
    ← Nat.totient_mul (Nat.coprime_of_squarefree_mul hsq),mass_formula hs hd]

theorem weight_gap {P n : ℕ} (hs : Squarefree P) (hd : n ∣ P) (h1 : n ≠ 1) (h2 : n ≠ 2) :
    2 * mass P n ≤ P.totient := by
  have ht := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hs.squarefree_of_dvd hd).ne_zero)
  have he : n.totient ≠ 1 := fun h => (Nat.totient_eq_one_iff.mp h).elim h1 h2
  rw [← mass_formula hs hd, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem totient_lower {n : ℕ} (hs : Squarefree n) :
    n ≤ 2 * n.totient^2 := by
  have ht : n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]
  rw [ht, ← Finset.prod_pow]
  have step (s : Finset ℕ) (h : ∀ p ∈ s, 3 ≤ p) :
      ∏ p ∈ s, p ≤ ∏ p ∈ s, (p-1)^2 := by
    apply prod_le_prod
    intro p hp
    have h1 : 2 ≤ p-1 := by have := h p hp; omega
    have h2 := Nat.mul_le_mul_left (p-1) h1
    rw [sq]
    omega
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
  by_cases h : 2 ∈ n.primeFactors
  · have hu : ∀ p ∈ n.primeFactors.erase 2, 3 ≤ p := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_erase.mp hp
      have := (Nat.prime_of_mem_primeFactors hb).two_le
      omega
    rw [← mul_prod_erase _ (fun p : ℕ => p) h, ← mul_prod_erase _ (fun p : ℕ => (p-1)^2) h]
    simpa using Nat.mul_le_mul_left 2 (step _ hu)
  · have hu : ∀ p ∈ n.primeFactors, 3 ≤ p := by
      intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      by_contra! e
      exact h (by rwa [show 2=p by omega])
    exact (step _ hu).trans (Nat.le_mul_of_pos_left _ (by decide))

/-- If a product of primes bounded by Y reaches H with H² ≤ Y, one of
its divisors is between H and Y. -/
theorem middle_factor {Y H : ℕ} (hp0 : 0 < H) (hh : H^2 ≤ Y) (s : Finset ℕ)
    (hi : ∀ p ∈ s, p ≤ Y) (lo : H ≤ ∏ p ∈ s, p) :
    ∃ W, W ∣ ∏ p ∈ s, p ∧ H ≤ W ∧ W ≤ Y := by
  have hy : H ≤ Y := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hh
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at lo ⊢
    exact ⟨1,dvd_refl _,lo,le_trans hp0 hy⟩
  | @insert p s hps ih =>
    rw [prod_insert hps] at lo ⊢
    by_cases ht : H ≤ ∏ q ∈ s, q
    · obtain ⟨W,hw,hw',hw''⟩ := ih (fun q hq => hi q (mem_insert_of_mem hq)) ht
      exact ⟨W,dvd_mul_of_dvd_right hw _,hw',hw''⟩
    by_cases hp : H ≤ p
    · exact ⟨p,dvd_mul_right _ _,hp,hi p (mem_insert_self _ _)⟩
    refine ⟨_,dvd_refl _,lo,?_⟩
    exact (Nat.mul_le_mul (le_of_not_ge hp) (le_of_not_ge ht)).trans ((sq H).symm.trans_le hh)

#print axioms totient_lower
end ReciprocalLaw
