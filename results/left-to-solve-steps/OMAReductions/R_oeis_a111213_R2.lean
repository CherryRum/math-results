import Mathlib

/- Only the H1 definition from the reduction by @vick33, after @classicluna. -/
open Finset Filter Real Nat
open scoped Classical
namespace OMA.R_oeis_a111213_R2

def H1 : Prop := ∀ᶠ t : ℕ in atTop, ((range (t^4+1)).filter (fun k : ℕ =>
    ¬∃ p : ℕ, p.Prime ∧ k^2 < p ∧ p < (k+1)^2)).card ≤ t^3

end OMA.R_oeis_a111213_R2
