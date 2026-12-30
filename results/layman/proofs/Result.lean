import Sound
import Certificate
import Powers

namespace Layman
open ConjectureLab
/-- Exactly the first 514 Sophie Germain primes, checked by kernel computation.
The 513 positive orders satisfy Layman's condition. -/
theorem checked :
    (primes 6042).length = 514 ∧
    (primes 6042).Pairwise (· < ·) ∧
    (∀ x, x ∈ primes 6042 ↔ x < 36257 ∧ x.Prime ∧ (2*x+1).Prime) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ 513 → row (read (primes 6042)) i 0 = 1 ∨
      row (read (primes 6042)) i 0 = 3) := by
  exact ⟨cert.1,sorted _,members _,conclude (n:=511) cert.1 cert.2⟩

#print axioms checked
#print axioms no_adjacent
#print axioms prefix_iff_ones
#print axioms first_failure
#print axioms same_states
#print axioms shadow_iff
#print axioms shadow_good
#print axioms power_rule
end Layman
