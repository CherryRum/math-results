import AbsoluteDifferences
import Mathlib.Data.Nat.Prime.Basic

/-!
Reduction of the finite form of Layman's conjecture (OEIS A080209).
Only the first n+3 terms are used. No infinitude hypothesis is made.
-/
namespace Layman
open ConjectureLab
set_option maxHeartbeats 900000

def Sophie (x : ℕ) := x.Prime ∧ (2*x+1).Prime

/-- Holds for any prefix of length n+3 of the Sophie Germain primes.
No value of p beyond the last member of that prefix is constrained. -/
structure Prefix (p : ℕ → ℕ) (n : ℕ) : Prop where
  first : p 0 = 2
  second : p 1 = 3
  third : p 2 = 5
  tail : ∀ i ≤ n, 5 ≤ p (i+2) ∧ Sophie (p (i+2))

def norm (p : ℕ → ℕ) (i : ℕ) := (p (i+2)-5)/6
def unit (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | i+1 => 2*norm p i+3

def good (p : ℕ → ℕ) (m : ℕ) :=
  ∀ i : ℕ, 1 ≤ i → i ≤ m → row p i 0 = 1 ∨ row p i 0 = 3

def binary (a : ℕ → ℕ) (m : ℕ) :=
  ∀ i : ℕ, 1 ≤ i → i ≤ m → row a i 0 ≤ 1

def ones (a : ℕ → ℕ) (m : ℕ) :=
  ∀ i : ℕ, 1 ≤ i → i ≤ m → row a i 0 = 1

variable {p : ℕ → ℕ} {n m : ℕ}

lemma residue {x : ℕ} (b : 5 ≤ x) (h : Sophie x) : x%6=5 := by
  have u := h.1.eq_two_or_odd
  have v : ¬3 ∣ x := fun c => by have := h.1.eq_one_or_self_of_dvd 3 c; omega
  have w : ¬3 ∣ 2*x+1 := fun c => by have := h.2.eq_one_or_self_of_dvd 3 c; omega
  have q : x%6=1 ∨ x%6=3 ∨ x%6=5 := by
    have a : x%6%2=1 := by rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 6)];omega
    omega
  rcases q with q|q|q
  · exact (w ⟨4*(x/6)+1,by omega⟩).elim
  · exact (v ⟨2*(x/6)+1,by omega⟩).elim
  · exact q

lemma Prefix.cut (h : Prefix p n) (le : m ≤ n) : Prefix p m :=
  ⟨h.first,h.second,h.third,fun i a => h.tail i (a.trans le)⟩

lemma affine {a b : ℕ → ℕ} (u v k : ℕ)
    (e : ∀ i ≤ n, b (i+k)=u*a i+v) (j : ℕ) (r : 1 ≤ j) (i : ℕ) (l : i+j≤n) :
    row b j (i+k)=u*row a j i := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      simp only [row,show i+k+1=i+1+k by omega,e (i+1) l,e i (by omega)]
      rw [← Nat.dist_mul_left]
      unfold Nat.dist
      omega
    | succ j =>
      change Nat.dist (row b (j+1) (i+k+1)) (row b (j+1) (i+k)) =
        u*Nat.dist (row a (j+1) (i+1)) (row a (j+1) i)
      rw [show i+k+1=i+1+k by omega]
      rw [ih (by omega) (i+1) (by omega),ih (by omega) i (by omega),Nat.dist_mul_left]

lemma tail_row (h : Prefix p n) (j : ℕ) (r : 1 ≤ j) (l : j≤n) :
    row p j 2 = 6*row (norm p) j 0 := by
  apply affine (n:=n) 6 5 2 _ j r 0 (by omega)
  intro i hi
  have z := h.tail i hi
  have := residue z.1 z.2
  unfold norm
  omega

lemma unit_row (j : ℕ) (r : 1 ≤ j) :
    row (unit p) j 1 = 2*row (norm p) j 0 :=
  affine (n:=j) 2 3 1 (fun _ _ => rfl) j r 0 (by omega)

/-- Through the first possible failure, the second column has only two states. -/
lemma middle (h : Prefix p n) (hb : binary (norm p) n) :
    row p (n+1) 1 = 2 ∨ row p (n+1) 1 = 4 := by
  induction n with
  | zero => simp [row,h.second,h.third,Nat.dist]
  | succ n ih =>
    have a := ih (h.cut (Nat.le_succ n)) (fun i r l => hb i r (by omega))
    have b := hb (n+1) (by omega) le_rfl
    change Nat.dist (row p (n+1) 2) (row p (n+1) 1) = 2 ∨
      Nat.dist (row p (n+1) 2) (row p (n+1) 1) = 4
    rw [tail_row h _ (by omega) le_rfl,Nat.dist]
    omega

lemma forward (h : Prefix p n) (hb : binary (norm p) n) : good p (n+2) := by
  induction n with
  | zero =>
    intro i r l
    have a : i=1 ∨ i=2 := by omega
    rcases a with rfl|rfl <;> simp [row,h.first,h.second,h.third,Nat.dist]
  | succ n ih =>
    have f := ih (h.cut (Nat.le_succ n)) (fun i r l => hb i r (by omega))
    intro i r l
    by_cases d : i ≤ n+2
    · exact f i r d
    obtain rfl : i = n+1+2 := by omega
    have a := f (n+2) (by omega) le_rfl
    have b : row p (n+2) 1 = 2 ∨ row p (n+2) 1 = 4 := middle h hb
    change Nat.dist (row p (n+2) 1) (row p (n+2) 0) = 1 ∨
      Nat.dist (row p (n+2) 1) (row p (n+2) 0) = 3
    rw [Nat.dist]
    omega

/-- If the first nonbinary left entry is d at step n+1, then
Layman's first exception is exactly at step n+3 and is at least 6d-7. -/
theorem first_failure (h : Prefix p (n+1)) (hb : binary (norm p) n)
    (bad : 2 ≤ row (norm p) (n+1) 0) :
    good p (n+2) ∧ 5 ≤ row p (n+3) 0 ∧
    row p (n+3) 0 + row p (n+1) 1 + row p (n+2) 0 = 6 * row (norm p) (n+1) 0 := by
  have h' := h.cut (Nat.le_succ n)
  have a := forward h' hb
  have b := middle h' hb
  have c := a (n+2) (by omega) le_rfl
  refine ⟨a,?_⟩
  rw [show row p (n+3) 0 = Nat.dist (Nat.dist (row p (n+1) 2) (row p (n+1) 1))
        (row p (n+2) 0) from rfl,tail_row h _ (by omega) le_rfl]
  unfold Nat.dist
  omega

theorem prefix_iff_binary (h : Prefix p n) : good p (n+2) ↔ binary (norm p) n := by
  refine ⟨?_,forward h⟩
  induction n with
  | zero => intro _ _ _ _; omega
  | succ n ih =>
    intro f
    have b := ih (h.cut (Nat.le_succ n)) (fun i r l => f i r (by omega))
    intro i r l
    by_cases d : i ≤ n
    · exact b i r d
    obtain rfl : i = n+1 := by omega
    by_contra! z
    have a := (first_failure h b z).2.1
    have c := f (n+3) (by omega) le_rfl
    omega

theorem prefix_iff_ones (h : Prefix p n) : good p (n+2) ↔ ones (unit p) (n+1) := by
  rw [prefix_iff_binary h]
  constructor
  · intro b i r l
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases d : i=0
      · subst i; simp [row,unit,norm,h.third,Nat.dist]
      have a := b i (by omega) (by omega)
      rw [next_left_iff (ih (by omega) (by omega)),unit_row i (by omega)]
      omega
  intro u i r l
  have a := (next_left_iff (u i r (by omega))).mp (u (i+1) (by omega) (by omega))
  rw [unit_row i r] at a
  omega
end Layman
