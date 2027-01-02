module

public import ConjectureLab.Base.PrimeIntervals

/-! Exact counts, including the endpoint convention at perfect squares. -/

@[expose] public section

namespace ConjectureLab
open Finset

theorem primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem primeAt_gap {i : ℕ} (hi : 1 ≤ i) :
    primeAt (i+1) = primeAt i + 2 ∨ primeAt i + 4 ≤ primeAt (i+1) := by
  have lo : i + 2 ≤ primeAt i := Nat.add_two_le_nth_prime i
  have inc : primeAt i < primeAt (i+1) := primeAt_strictMono (Nat.lt_succ_self i)
  have f : (primeAt i).Prime := Nat.prime_nth_prime i
  have g : (primeAt (i+1)).Prime := Nat.prime_nth_prime (i+1)
  obtain ⟨u,hu⟩ := f.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := g.odd_of_ne_two (by omega)
  omega

theorem primeCount_mono {a b c d : ℕ} (hl : a ≤ b) (hr : c ≤ d) :
    primeCount b c ≤ primeCount a d := by
  apply card_le_card
  intro p hp
  obtain ⟨hp, hprime⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hp
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl.trans_lt h₁, h₂.trans_le hr⟩, hprime⟩

/-- Count the integers in (a,b] by using the open upper endpoint b+1. -/
theorem primeCount_succ_add {a b : ℕ} (h : a ≤ b) :
    primeCount a (b+1) + a.primeCounting = b.primeCounting := by
  have eq : (Ioo a (b+1)).filter Nat.Prime = b.primesLE \ a.primesLE := by
    ext p
    simp only [mem_filter, mem_Ioo, mem_sdiff, Nat.mem_primesLE, Nat.lt_succ_iff]
    grind
  rw [primeCount, eq, ← Nat.primesLE_card_eq_primeCounting,
    ← Nat.primesLE_card_eq_primeCounting, card_sdiff_add_card_eq_card (Nat.primesLE_mono h)]

theorem primeCount_sq_add {a b : ℕ} (h : a ≤ b) :
    primeCount (a^2) (b^2) + (a^2).primeCounting = (b^2).primeCounting := by
  have eq : primeCount (a^2) (b^2) = primeCount (a^2) (b^2+1) := by
    unfold primeCount
    congr 1
    ext p
    have : ¬ Nat.Prime (b^2) := Nat.Prime.not_prime_pow le_rfl
    simp only [mem_filter, mem_Ioo, Nat.lt_succ_iff]
    grind
  rw [eq, primeCount_succ_add (Nat.pow_le_pow_left h 2)]

theorem primeCount_sq_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    primeCount (a^2) (c^2) = primeCount (a^2) (b^2) + primeCount (b^2) (c^2) := by
  have := primeCount_sq_add hab
  have := primeCount_sq_add hbc
  have := primeCount_sq_add (hab.trans hbc)
  omega

/-- A(n), the number of primes in the nth open square interval. -/
def rowCount (n : ℕ) : ℕ := primeCount (n^2) ((n+1)^2)

theorem two_rows (n : ℕ) :
    primeCount (n^2) ((n+2)^2) = rowCount n + rowCount (n+1) :=
  primeCount_sq_split (Nat.le_succ n) (Nat.le_succ (n+1))

end ConjectureLab
