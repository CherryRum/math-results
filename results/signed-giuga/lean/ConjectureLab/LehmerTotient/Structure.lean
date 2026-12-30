module

public import ConjectureLab.LehmerTotient.Statement
public import Mathlib.Algebra.BigOperators.ModEq

@[expose] public section

namespace ConjectureLab.LehmerTotient
open Finset

/-- A composite solution must have an integral quotient strictly greater than one. -/
theorem exists_index {n : ℕ} (h : Counterexample n) :
    ∃ k : ℕ, 2 ≤ k ∧ n = k * n.totient + 1 := by
  obtain ⟨hn, ⟨k, hk⟩, hc⟩ := h
  rw [mul_comm] at hk
  refine ⟨k, ?_, by omega⟩
  by_contra! hl
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp only [zero_mul] at hk
    omega
  · rw [one_mul] at hk
    exact hc ((Nat.totient_eq_iff_prime (by omega : 0 < n)).mp hk.symm)

/-- Euler's product formula simplifies for a squarefree number. -/
theorem totient_product {n : ℕ} (hs : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]

/-- If 3 is present, every other prime contributes 1 to the totient modulo 3. -/
theorem index_mod_three {n k : ℕ} (h : Counterexample n) (d : 3 ∣ n)
    (hk : n = k * n.totient + 1) : k % 3 = 1 := by
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, d, (squarefree h).ne_zero⟩
  have ht : n.totient ≡ 2 [MOD 3] := by
    rw [totient_product (squarefree h)]
    refine Nat.prod_modEq_single (f := fun p : ℕ => p - 1) (a := 3) (fun hn => (hn hm).elim) ?_
    intro p hp hne
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hnot : ¬ 3 ∣ p := fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp hd).symm
    have hi := incompatible_pair h Nat.prime_three hprime d (Nat.dvd_of_mem_primeFactors hp)
    change (p - 1) % 3 = 1 % 3
    omega
  have hz := Nat.modEq_zero_iff_dvd.mpr d
  conv_lhs at hz => rw [hk]
  have he := ((Nat.ModEq.refl k).mul ht).add (Nat.ModEq.refl 1)
  have he' : k * 2 + 1 ≡ 0 [MOD 3] := he.symm.trans hz
  change (k * 2 + 1) % 3 = 0 % 3 at he'
  omega

end ConjectureLab.LehmerTotient
