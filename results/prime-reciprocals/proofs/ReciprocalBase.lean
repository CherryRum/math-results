import Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Extracted from SignedGiuga.Recover in studies-v1.2.0. -/
namespace SignedGiuga
open Finset

def S (d : ℕ) : ℚ := ∑ p ∈ d.primeFactors, (1 : ℚ) / p

theorem S_mul {a b : ℕ} (h : Squarefree (a*b)) : S (a*b) = S a + S b := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h.ne_zero
  unfold S
  rw [Nat.primeFactors_mul ha hb, sum_union (Nat.coprime_of_squarefree_mul h).disjoint_primeFactors]

end SignedGiuga
