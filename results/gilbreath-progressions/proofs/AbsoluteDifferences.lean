module

public import Mathlib.Data.Nat.Dist

@[expose] public section

namespace ConjectureLab

/-- Row k of the absolute difference triangle, starting with row zero. -/
def row (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => a
  | k+1 => fun i => Nat.dist (row a k (i+1)) (row a k i)

/-- Entry i of row k only uses the k+1 input values starting at i. -/
theorem row_local {a b : ℕ → ℕ} (k i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i+k → a j = b j) : row a k i = row b k i := by
  induction k generalizing i with
  | zero => exact h i le_rfl le_rfl
  | succ k ih =>
    simp only [row]
    rw [ih (i+1) (fun j l u => h j (by omega) (by omega)),
        ih i (fun j l u => h j l (by omega))]

/-- The next left entry stays at 1 precisely for two possible neighboring values. -/
theorem next_left_iff {a : ℕ → ℕ} {k : ℕ} (h : row a k 0 = 1) :
    row a (k+1) 0 = 1 ↔ row a k 1 = 0 ∨ row a k 1 = 2 := by
  change Nat.dist (row a k 1) (row a k 0) = 1 ↔ _
  rw [h, Nat.dist]
  constructor <;> intro h1 <;> omega

end ConjectureLab
