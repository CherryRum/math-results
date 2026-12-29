import Mathlib.Data.List.Permutation
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Defs
namespace Audit.Zhu
set_option maxHeartbeats 30000000
set_option maxRecDepth 60000

/-- Positions numbered from 1. A triple starting at the first entry has centre 2. -/
def centers (i : ℕ) : List ℕ → List ℕ
  | a :: b :: c :: t =>
    if b < a ∧ c < b then i :: centers (i+1) (b :: c :: t)
    else centers (i+1) (b :: c :: t)
  | _ => []

def words (n : ℕ) := (List.range' 1 n).permutations'
theorem all_words (n : ℕ) (s : List ℕ) : s ∈ words n ↔ s.Perm (List.range' 1 n) :=
  List.mem_permutations'
theorem no_duplicates (n : ℕ) : (words n).Nodup := by
  exact (List.permutations_perm_permutations' _).nodup_iff.mp
    (List.nodup_permutations _ (List.nodup_range' _ (by decide)))
def d (n i : ℕ) := ((words n).filter (fun w => decide (centers 2 w = [i]))).length
theorem count2 : d 7 2 = 426 := by decide +kernel
theorem count3 : d 7 3 = 363 := by decide +kernel
theorem count4 : d 7 4 = 462 := by decide +kernel
theorem count5 : d 7 5 = 363 := by decide +kernel
theorem count6 : d 7 6 = 426 := by decide +kernel

/-- Even-index branch of Conjecture 6.3, cross multiplied. -/
def EvenBranch := ∀ n i : ℕ, 2 ≤ i → i < (n+1)/2-1 → Even i →
  d n i * d n (i+3) > d n (i+2) * d n (i+1)
theorem counterexample : ¬ EvenBranch := by
  intro t
  have h : d 7 2 * d 7 5 > d 7 4 * d 7 3 := t 7 2 (by decide) (by decide) ⟨1,rfl⟩
  rw [count2,count5,count4,count3] at h
  exact (by decide : ¬ 426*363 > 462*363) h
/-- At the exceptional pair, the inequality between rational ratios is reversed. -/
theorem ratios_reversed :
    0 < d 7 3 ∧ 0 < d 7 5 ∧ (d 7 2 : ℚ) / d 7 3 < (d 7 4 : ℚ) / d 7 5 := by
  rw [count2, count3, count4, count5]
  norm_num

#print axioms ratios_reversed
#print axioms all_words
#print axioms no_duplicates
#print axioms count2
#print axioms count3
#print axioms count4
#print axioms count5
#print axioms count6
#print axioms counterexample
end Audit.Zhu
