import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Factorial

/- Exact H1 definition only from the public reduction by @ytako6706-max. -/
namespace OMA.R_oeis_a339907_R1

def H1 : Prop :=
  ∀ n k : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card → n.primeFactors.card ≤ 14 →
    2 ≤ k → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → k * Nat.totient n ≠ n - 1

end OMA.R_oeis_a339907_R1
