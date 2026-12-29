module
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.List.GetD

@[expose] public section
namespace LocalGoldbach.SquareFourierExample
open Finset

/-- One unnormalized box pass, with zeros outside the coefficient list. -/
def boxPass (h : ℕ) (a : List ℤ) : List ℤ :=
  (List.range (a.length+h-1)).map fun i =>
    ∑ j ∈ range h, if j ≤ i then a.getD (i-j) 0 else 0

def base : List ℤ :=
  (List.range 224).map fun j => if IsPrimePow (12545+j) then 17 else -2

def boxOutput : List ℤ := boxPass 19 (boxPass 19 (boxPass 19 base))

theorem prime_pow_minFac (j : Fin 224) :
    IsPrimePow (12545+j.val) → (12545+j.val).minFac = 12545+j.val := by
  have h : ∀ i : Fin 224, IsPrimePow (12545+i.val) →
      (12545+i.val).minFac = 12545+i.val := by decide +kernel
  exact h j

theorem prime_pow_count :
    ((range 224).filter (fun j => IsPrimePow (12545+j))).card = 25 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem box_output_energy : (boxOutput.map (fun x => x^2)).sum < 35*(19:ℤ)^6 := by
  decide +kernel

#print axioms prime_pow_minFac
#print axioms prime_pow_count
#print axioms box_output_energy
end LocalGoldbach.SquareFourierExample
