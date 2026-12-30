import Pattern

/-!
Replace every term past 2 and 3 by its least residue modulo twelve.
The resulting sequence always obeys the proposed restriction, and agrees
with the true transform up to the first failure.
-/
namespace Layman
open ConjectureLab
set_option maxHeartbeats 900000
variable {p : ℕ → ℕ} {n : ℕ}
def shadow (p : ℕ → ℕ) (i : ℕ) := p i % 12

lemma shadow_prefix (h : Prefix p n) : Prefix (shadow p) n := by
  refine ⟨by simp [shadow,h.first],by simp [shadow,h.second],by simp [shadow,h.third],?_⟩
  intro i hi
  have v := h.tail i hi
  have a := residue v.1 v.2
  have b : shadow p (i+2) % 6 = 5 := by
    rw [shadow,Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 12),a]
  have c : shadow p (i+2) < 12 := Nat.mod_lt _ (by decide)
  have d : shadow p (i+2) = 5 ∨ shadow p (i+2) = 11 := by omega
  rcases d with e|e <;> rw [e] <;> unfold Sophie <;> decide

theorem shadow_good (h : Prefix p n) : good (shadow p) (n+2) := by
  apply forward (shadow_prefix h)
  intro i _ l
  have all : ∀ j, j ≤ n → norm (shadow p) j ≤ 1 := by
    intro j _
    unfold norm shadow
    omega
  have limit (k j : ℕ) (b : j+k ≤ n) : row (norm (shadow p)) k j ≤ 1 := by
    induction k generalizing j with
    | zero => exact all j b
    | succ k ih =>
      have u := ih j (by omega)
      have v := ih (j+1) (by omega)
      change Nat.dist (row (norm (shadow p)) k (j+1)) (row (norm (shadow p)) k j) ≤ 1
      rw [Nat.dist]
      omega
  exact limit i 0 (by omega)

/-- An exact finite test by reduction modulo twelve before forming differences. -/
theorem shadow_iff (h : Prefix p n) :
    good p (n+2) ↔ ∀ j ≤ n+2, row p j 0 = row (shadow p) j 0 := by
  constructor
  · intro a j b
    rcases j with _|_|j
    · simp [row,shadow,h.first]
    · simp [row,shadow,h.first,h.second]
    have v := h.cut (by omega : j ≤ n)
    exact (same_states v (shadow_prefix v) (fun i r l => a i r (by omega)) (shadow_good v)
      (fun i _ => by simp [shadow])).2
  intro a j r l
  rw [a j l]
  exact shadow_good h j r l
end Layman
