import OMAReductions.R_oeis_a339907_R1

-- Credit: @CherryRum
/-!
# Completion of a squarefree prefix in the large-factor branch of A339907

Write n = m * p with p the largest prime factor. If k * φ(n) = n - 1,
then (k * φ(m) - m) * (p - 1) = m - 1. Thus there is only one possible
value of p for each prefix and index. H1 gives the small-index restriction
when the full factor count is at most 30. H2 and H3 are separate prime
exclusion problems for the two prefix ranges. The completion identity is
elementary and is also used in the local ConjectureLab search.
-/

namespace OMA.R_oeis_a339907_R1_H2_R2

open Finset

def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → ¬ n.Prime → 2 ≤ k → k * n.totient = n - 1 →
    n.primeFactors.card ≤ 30 → k = 2 ∧ ¬ 3 ∣ n

def H2 : Prop :=
  ∀ m : ℕ, Odd m → Squarefree m → 14 ≤ m.primeFactors.card →
    m.primeFactors.card ≤ 29 → ¬ 3 ∣ m → m < 2 * m.totient →
    (2 * m.totient - m) ∣ (m - 1) →
    (∀ q ∈ m.primeFactors, q < (m - 1) / (2 * m.totient - m) + 1) →
    ¬ ((m - 1) / (2 * m.totient - m) + 1).Prime

def H3 : Prop :=
  ∀ m k : ℕ, Odd m → Squarefree m → 30 ≤ m.primeFactors.card →
    2 ≤ k → m < k * m.totient → (k * m.totient - m) ∣ (m - 1) →
    (∀ q ∈ m.primeFactors, q < (m - 1) / (k * m.totient - m) + 1) →
    ¬ ((m - 1) / (k * m.totient - m) + 1).Prime

theorem product_formula {n : ℕ} (hs : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a339907_R1.H2 := by
  intro small low high n k ho hs hc hk _ he
  have hn : 1 < n := Nat.nonempty_primeFactors.mp (card_pos.mp (by omega))
  have hnp : ¬ n.Prime := by
    intro h
    simp [h.primeFactors] at hc
  have hne : n.primeFactors.Nonempty := card_pos.mp (by omega)
  let p := n.primeFactors.max' hne
  have hp : p ∈ n.primeFactors := max'_mem _ hne
  have hprime := Nat.prime_of_mem_primeFactors hp
  let m := ∏ q ∈ n.primeFactors.erase p, q
  have hm : m.primeFactors = n.primeFactors.erase p :=
    Nat.primeFactors_prod fun q hq => Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)
  have hcard : m.primeFactors.card = n.primeFactors.card - 1 := by
    rw [hm, card_erase_of_mem hp]
  have hmp : 1 < m := Nat.nonempty_primeFactors.mp (card_pos.mp (by omega))
  have hmul : m * p = n := by
    rw [mul_comm]
    exact (mul_prod_erase _ _ hp).trans (Nat.prod_primeFactors_of_squarefree hs)
  have hd : m ∣ n := ⟨p, hmul.symm⟩
  have hodd := ho.of_dvd_nat hd
  have hsq := hs.squarefree_of_dvd hd
  have hphi : n.totient = m.totient * (p - 1) := by
    rw [product_formula hs, product_formula hsq, hm, mul_comm,
        mul_prod_erase _ (fun q : ℕ => q - 1) hp]
  have last : (k * m.totient - m) * (p - 1) = m - 1 := by
    have hpred := congrArg (m * ·) (Nat.sub_add_cancel (show 1 ≤ p from hprime.pos))
    rw [Nat.mul_add, mul_one, hmul] at hpred
    rw [hphi, ← mul_assoc] at he
    rw [Nat.sub_mul]
    omega
  have hpos : m < k * m.totient := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad, zero_mul] at last
    omega
  have hdvd : k * m.totient - m ∣ m - 1 := ⟨p - 1, last.symm⟩
  have key : (m - 1) / (k * m.totient - m) + 1 = p := by
    rw [← last, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hpos),
        Nat.sub_add_cancel hprime.pos]
  have hmax : ∀ q ∈ m.primeFactors, q < (m - 1) / (k * m.totient - m) + 1 := by
    rw [key, hm]
    intro q hq
    have h := mem_erase.mp hq
    exact lt_of_le_of_ne (le_max' _ _ h.2) h.1
  have hpr : ((m - 1) / (k * m.totient - m) + 1).Prime := key.symm ▸ hprime
  by_cases h : n.primeFactors.card ≤ 30
  · obtain ⟨rfl, h3⟩ := small n k hn hnp hk he h
    exact low m hodd hsq (by omega) (by omega) (fun d => h3 (d.trans hd)) hpos hdvd hmax hpr
  exact high m k hodd hsq (by omega) hk hpos hdvd hmax hpr

end OMA.R_oeis_a339907_R1_H2_R2
