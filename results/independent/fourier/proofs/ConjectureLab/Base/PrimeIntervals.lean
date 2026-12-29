module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic.Choose

/-! Tools for open prime intervals. All prime indices start at zero. -/

@[expose] public section

namespace ConjectureLab
open Finset

noncomputable abbrev primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- Number of primes strictly between two natural numbers. -/
def primeCount (a b : ℕ) : ℕ := ((Ioo a b).filter Nat.Prime).card

/-- The open interval from n² to (n+1)² contains a prime. -/
def SquareRow (n : ℕ) : Prop :=
  ∃ p : ℕ, n^2 < p ∧ p < (n+1)^2 ∧ p.Prime

theorem primeCount_pos_iff (a b : ℕ) :
    0 < primeCount a b ↔ ∃ p : ℕ, a < p ∧ p < b ∧ p.Prime := by
  simp only [primeCount, card_pos, Finset.Nonempty, mem_filter, mem_Ioo, and_assoc]

/-- Choosing a witness in each disjoint row gives a lower bound for the whole block. -/
theorem rows_lower_bound {a b m : ℕ} (hab : a + m ≤ b)
    (h : ∀ k : ℕ, a ≤ k → k < a + m → SquareRow k) :
    m ≤ primeCount (a^2) (b^2) := by
  let s := Ico a (a+m)
  have hs : ∀ k ∈ s, ∃ p : ℕ, k^2 < p ∧ p < (k+1)^2 ∧ p.Prime :=
    fun k hk => h k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
  choose! f hf using hs
  have lt : ∀ i ∈ s, ∀ j ∈ s, i < j → f i < f j := by
    intro i hi j hj hij
    exact ((hf i hi).2.1.trans_le (Nat.pow_le_pow_left hij 2)).trans (hf j hj).1
  have size : s.card = m := by simp [s]
  unfold primeCount
  refine le_trans (le_of_eq size.symm) ?_
  apply card_le_card_of_injOn f
  · intro i hi
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    obtain ⟨x,y,z⟩ := hf i hi
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨(Nat.pow_le_pow_left l 2).trans_lt x,
      y.trans_le (Nat.pow_le_pow_left (show i+1 ≤ b by omega) 2)⟩, z⟩
  · intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun hji => (lt j hj i hi hji).ne he.symm)
      (le_of_not_gt fun hij => (lt i hi j hj hij).ne he)

end ConjectureLab
