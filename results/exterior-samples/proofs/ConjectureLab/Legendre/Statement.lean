module

public import ConjectureLab.Base.PrimeIntervals

@[expose] public section

namespace ConjectureLab.Legendre

/-- Legendre's conjecture, with the necessary lower bound n ≥ 1. -/
def Conjecture : Prop := ∀ n : ℕ, 1 ≤ n → SquareRow n

theorem iff_count :
    Conjecture ↔ ∀ n : ℕ, 1 ≤ n → 0 < primeCount (n^2) ((n+1)^2) := by
  simp only [Conjecture, SquareRow, primeCount_pos_iff]

/-- A finite check and a uniform tail together cover the conjecture. -/
theorem of_cutoff (N : ℕ) (hsmall : ∀ n, 1 ≤ n → n ≤ N → SquareRow n)
    (hlarge : ∀ n, N < n → SquareRow n) : Conjecture := by
  intro n hn
  exact (le_or_gt n N).elim (hsmall n hn) (hlarge n)

end ConjectureLab.Legendre
