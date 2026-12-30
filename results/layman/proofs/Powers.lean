import Shadow

namespace Layman
open ConjectureLab
set_option maxHeartbeats 1200000

lemma iterate (a : ℕ → ℕ) (r s i : ℕ) : row (row a r) s i = row a (r+s) i := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    change Nat.dist (row (row a r) s (i+1)) (row (row a r) s i) = _
    rw [ih,ih]
    rfl

lemma dyadic (m : ℕ) (a : ℕ → ℕ) (i : ℕ)
    (b : ∀ l, i ≤ l → l ≤ i+2^m → a l%2=a i%2) :
    (row a (2^m) i + a i) % 4 = a (i+2^m) % 4 := by
  induction m generalizing a i with
  | zero =>
    simp only [pow_zero] at *
    have v := b (i+1) (by omega) le_rfl
    change (Nat.dist (a (i+1)) (a i) + a i) % 4 = a (i+1) % 4
    rw [Nat.dist]
    omega
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_two] at b ⊢
    have app (l : ℕ) (u : i ≤ l) (v : l ≤ i+2^m) :=
      ih a l (fun j h k => (b j (by omega) (by omega)).trans (b l u (by omega)).symm)
    have ev (l : ℕ) (u : i ≤ l) (v : l ≤ i+2^m) : row a (2^m) l%2=0 := by
      have t := app l u v
      have x := b l u (by omega)
      have y := b (l+2^m) (by omega) (by omega)
      omega
    have f := ih (row a (2^m)) i
      (fun l u v => (ev l u v).trans (ev i le_rfl (Nat.le_add_right _ _)).symm)
    rw [iterate] at f
    have x := app i le_rfl (Nat.le_add_right _ _)
    have y := app (i+2^m) (Nat.le_add_right _ _) le_rfl
    rw [Nat.add_assoc] at y
    have z := ev i le_rfl (Nat.le_add_right _ _)
    omega

/-- At a power of two, the second entry determines which residue was read. -/
theorem power_rule {p : ℕ → ℕ} {n : ℕ} (h : Prefix p n) (f : good p (n+2))
    (m : ℕ) (d : 2^m=n+1) :
    (p (n+2)%12=5 ∧ row p (n+2) 0=1) ∨
    (p (n+2)%12=11 ∧ row p (n+1) 0 + row p (n+2) 0=4) := by
  have u := (h.tail n le_rfl)
  have a := middle h ((prefix_iff_binary h).mp f)
  have b := f (n+1) (by omega) (by omega)
  have c := residue u.1 u.2
  have e := dyadic m p 1 (by
    intro l lo hi
    rw [h.second]
    by_cases t : l=1
    · rw [t,h.second]
    obtain ⟨i,rfl⟩ : ∃ i, l=i+2 := ⟨l-2,by omega⟩
    have v := h.tail i (by omega)
    have := v.2.1.eq_two_or_odd
    omega)
  rw [d,h.second,show 1+(n+1)=n+2 by omega] at e
  have z : row p (n+2) 0 = Nat.dist (row p (n+1) 1) (row p (n+1) 0) := rfl
  rw [Nat.dist] at z
  have o : p (n+2)%12=5 ∨ p (n+2)%12=11 := by
    have t : p (n+2)%12%6=5 := by rw [Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 12),c]
    omega
  rw [← Nat.mod_mod_of_dvd (p (n+2)) (by decide : 4 ∣ 12)] at e
  rcases o with o|o <;> rw [o] at e <;> omega
end Layman
