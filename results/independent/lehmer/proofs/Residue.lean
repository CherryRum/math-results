import LehmerCases

/- Consequences of the checked local Lehmer certificates, with a uniform congruence.
   The factor-of-two argument follows ConjectureLab/LehmerTotient/TailSieve.lean.
   The parity of the number of prime factors gives the extra bit in the case of 15. -/
namespace LehmerResidue
open Finset ConjectureLab.LehmerTotient

variable {n : ℕ}
theorem small_rank (h : Counterexample n) (hr : n.primeFactors.card ≤ 30) :
    15 ≤ n.primeFactors.card ∧ 10^26 < n ∧ ¬ 3 ∣ n ∧ n = 2 * n.totient + 1 := by
  obtain ⟨k,hk,he⟩ := exists_index h
  refine ⟨fifteen_le_card h, ten_pow_26_lt h, fun d => ?_, ?_⟩
  · exact (Nat.not_succ_le_self 30) ((thirty_one_le_of_three_dvd h d).trans hr)
  · have hs : k = 2 := by
      by_contra ne
      have := thirty_one_le_of_large_index h (by omega) he
      omega
    exact hs ▸ he

private theorem twos (h : Counterexample n) (s : Finset ℕ) (sub : s ⊆ n.primeFactors) :
    2 ^ s.card ∣ ∏ p ∈ s, (p - 1) := by
  have ev : ∀ p ∈ s, 2 ∣ p - 1 := by
    intro p hp
    have := Nat.odd_iff.mp ((odd h).of_dvd_nat (Nat.dvd_of_mem_primeFactors (sub hp)))
    omega
  simpa only [prod_const] using prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p-1) ev

/-- An odd number of odd factors cannot all be 3 modulo 4 if their product is 1 modulo 4. -/
theorem extra_at_fifteen (h : Counterexample n) (hr : n.primeFactors.card = 15) :
    2^16 ∣ n.totient := by
  have t := twos h n.primeFactors (by exact fun _ hp => hp)
  rw [← totient_product (squarefree h), hr] at t
  have prev : 4 ∣ n-1 := (dvd_trans (by decide : 4 ∣ 2^15) t).trans h.2.1
  have ex : ∃ p ∈ n.primeFactors, 4 ∣ p-1 := by
    by_contra! none
    have eq : (∏ p ∈ n.primeFactors, p) ≡ ∏ _p ∈ n.primeFactors, 3 [MOD 4] := by
      apply Nat.ModEq.prod
      intro p hp
      have hp1 := Nat.odd_iff.mp ((odd h).of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
      have hp2 := none p hp
      change p % 4 = 3 % 4
      omega
    rw [Nat.prod_primeFactors_of_squarefree (squarefree h),prod_const,hr] at eq
    change n % 4 = 3^15 % 4 at eq
    have := h.1
    omega
  obtain ⟨p,hp,hd⟩ := ex
  have tail := twos h (n.primeFactors.erase p) (erase_subset p _)
  rw [card_erase_of_mem hp,hr] at tail
  rw [totient_product (squarefree h),← mul_prod_erase _ _ hp]
  rw [show (2 : ℕ)^16 = 4 * 2^(15-1 : ℕ) by decide]
  exact Nat.mul_dvd_mul hd tail

/-- A necessary congruence for every composite solution, without a rank cutoff. -/
theorem residue (h : Counterexample n) : n % 131072 = 1 := by
  have t := twos h n.primeFactors (by exact fun _ hp => hp)
  rw [← totient_product (squarefree h)] at t
  have g : 131072 ∣ n-1 := by
    by_cases u : n.primeFactors.card ≤ 30
    · obtain ⟨hr,_,_,eq⟩ := small_rank h u
      have gain : 2^16 ∣ n.totient := by
        by_cases e : n.primeFactors.card = 15
        · exact extra_at_fifteen h e
        exact (pow_dvd_pow 2 (by omega : 16 ≤ n.primeFactors.card)).trans t
      rw [show n-1 = 2*n.totient by omega]
      exact Nat.mul_dvd_mul_left 2 gain
    exact ((pow_dvd_pow 2 (by omega : 17 ≤ n.primeFactors.card)).trans t).trans h.2.1
  have := h.1
  omega

end LehmerResidue
