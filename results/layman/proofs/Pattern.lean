import Layman

/-!
The restriction on neighboring entries is unconditional.
The modulo-twelve reconstruction theorem is valid on good prefixes.
-/
namespace Layman
open ConjectureLab
set_option maxHeartbeats 900000
variable {p q : ℕ → ℕ} {n : ℕ}

lemma middle_mod (h : Prefix p n) : row p (n+1) 1 % 6 = 2 ∨ row p (n+1) 1 % 6 = 4 := by
  induction n with
  | zero => simp [row,h.second,h.third,Nat.dist]
  | succ n ih =>
    have a := ih (h.cut (Nat.le_succ n))
    change Nat.dist (row p (n+1) 2) (row p (n+1) 1) % 6 = 2 ∨
      Nat.dist (row p (n+1) 2) (row p (n+1) 1) % 6 = 4
    rw [tail_row h _ (by omega) le_rfl,Nat.dist]
    omega

/-- For all positive rows up to the end of the prefix, consecutive
left entries are never both divisible by three. -/
theorem no_adjacent (h : Prefix p n) (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ n+1) :
    ¬(3 ∣ row p j 0 ∧ 3 ∣ row p (j+1) 0) := by
  obtain _|k := j
  · omega
  have b := middle_mod (h.cut (by omega : k ≤ n))
  change ¬(3 ∣ row p (k+1) 0 ∧ 3 ∣ Nat.dist (row p (k+1) 1) (row p (k+1) 0))
  rw [Nat.dist]
  rintro ⟨a,c⟩
  have t : 3 ∣ row p (k+1) 1 := by omega
  have u : row p (k+1) 1 % 6 % 3 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6),Nat.mod_eq_zero_of_dvd t]
  rcases b with b|b <;> rw [b] at u <;> omega

lemma parity {a b : ℕ → ℕ} (eq : ∀ i ≤ n, a i % 2 = b i % 2) (j i : ℕ)
    (hi : i+j ≤ n) : row a j i % 2 = row b j i % 2 := by
  induction j generalizing i with
  | zero => exact eq i hi
  | succ j ih =>
    have u := ih i (by omega)
    have v := ih (i+1) (by omega)
    change Nat.dist (row a j (i+1)) (row a j i) % 2 =
      Nat.dist (row b j (i+1)) (row b j i) % 2
    unfold Nat.dist
    omega

lemma same_binary (hp : Prefix p n) (hq : Prefix q n)
    (a : good p (n+2)) (b : good q (n+2))
    (eq : ∀ i ≤ n, p (i+2) % 12 = q (i+2) % 12) (j : ℕ) (r : 1 ≤ j) (l : j ≤ n) :
    row (norm p) j 0 = row (norm q) j 0 := by
  have u := (prefix_iff_binary hp).mp a j r l
  have v := (prefix_iff_binary hq).mp b j r l
  have e : ∀ i ≤ n, norm p i % 2 = norm q i % 2 := by
    intro i w
    have x := (hp.tail i w).1
    have y := (hq.tail i w).1
    have z := eq i w
    unfold norm
    omega
  have := parity e j 0 (by omega)
  omega

theorem same_states (hp : Prefix p n) (hq : Prefix q n)
    (a : good p (n+2)) (b : good q (n+2))
    (eq : ∀ i ≤ n, p (i+2) % 12 = q (i+2) % 12) :
    row p (n+1) 1 = row q (n+1) 1 ∧ row p (n+2) 0 = row q (n+2) 0 := by
  induction n with
  | zero => simp [row,hp.first,hp.second,hp.third,hq.first,hq.second,hq.third]
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (hp.cut (Nat.le_succ n)) (hq.cut (Nat.le_succ n))
      (fun i r l => a i r (by omega)) (fun i r l => b i r (by omega))
      (fun i l => eq i (by omega))
    have d : row p (n+2) 1 = row q (n+2) 1 := by
      change Nat.dist (row p (n+1) 2) (row p (n+1) 1) =
        Nat.dist (row q (n+1) 2) (row q (n+1) 1)
      rw [u,tail_row hp _ (by omega) le_rfl,tail_row hq _ (by omega) le_rfl,
          same_binary hp hq a b eq _ (by omega) le_rfl]
    refine ⟨d,?_⟩
    change Nat.dist (row p (n+2) 1) (row p (n+2) 0) =
      Nat.dist (row q (n+2) 1) (row q (n+2) 0)
    rw [d,v]
end Layman
