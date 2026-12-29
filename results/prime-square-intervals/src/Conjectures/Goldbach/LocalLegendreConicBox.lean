module

public import Conjectures.Goldbach.LocalLegendreConicDirections
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.SumTwoSquares

@[expose] public section
namespace LocalGoldbach.ConicBox

/-- The negative-norm equation is written without truncated subtraction. -/
def Circle (m x y : ℕ) := x^2+y^2=m
def Ellipse (m x y : ℕ) := x^2+2*y^2=m
def Hyperbola (m x y : ℕ) := x^2+m=2*y^2
def InBox (F : ℕ → ℕ → ℕ → Prop) (n m : ℕ) :=
  ∃ x y : ℕ, x ≤ n ∧ y ≤ n ∧ F m x y

/-- A collision in the square grid gives a nonzero short vector on the modular line. -/
theorem short_vector {n m : ℕ} (h : m < (n+1)^2) (hm : 0 < m) (r : ZMod m) :
    ∃ x y : ℤ, x.natAbs ≤ n ∧ y.natAbs ≤ n ∧ (x ≠ 0 ∨ y ≠ 0) ∧
      (x : ZMod m) = r*(y : ZMod m) := by
  let : NeZero m := ⟨hm.ne'⟩
  let f (z : Fin (n+1) × Fin (n+1)) : ZMod m := (z.1.val:ZMod m)-r*z.2.val
  obtain ⟨u,v,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [pow_two] using h)
  let x : ℤ := (u.1.val:ℤ)-v.1.val
  let y : ℤ := (u.2.val:ℤ)-v.2.val
  have bound (a b : Fin (n+1)) : ((a.val:ℤ)-b.val).natAbs ≤ n := by
    have := a.isLt
    have := b.isLt
    omega
  refine ⟨x,y,bound _ _,bound _ _,?_,?_⟩
  · by_contra! hz
    apply hne
    exact Prod.ext (Fin.ext (by dsimp [x] at hz; omega))
      (Fin.ext (by dsimp [y] at hz; omega))
  · change _ - _ = _ - _ at he
    dsimp [x,y]; push_cast
    linear_combination he

private theorem short_norm {n m : ℕ} {d : ℤ} (lo : n^2 < m) (hi : m < (n+1)^2)
    (hs : IsSquare (d : ZMod m)) :
    ∃ x y : ℕ, x ≤ n ∧ y ≤ n ∧ (0 < x ∨ 0 < y) ∧ (m:ℤ) ∣ (x:ℤ)^2-d*(y:ℤ)^2 := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨u,v,hu,hv,hn,he⟩ := short_vector hi (by omega) r
  refine ⟨u.natAbs,v.natAbs,hu,hv,by simpa using hn,?_⟩
  rw [Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  rw [he,hr]
  ring

theorem prime_times_not_square {q a b : ℕ} (hq : q.Prime) (hb : b ≠ 0) : a^2 ≠ q*b^2 := by
  intro he
  have ha : a ≠ 0 := by rintro rfl; simp [hb,hq.ne_zero] at he
  have h := congrArg (fun z : ℕ => z.factorization q) he
  simp [Nat.factorization_pow,Nat.factorization_mul hq.ne_zero (pow_ne_zero _ hb),
    Nat.Prime.factorization_self hq] at h
  omega

theorem circle_box {n p : ℕ} [Fact p.Prime] (hi : p < (n+1)^2) (hp : p%4 ≠ 3) :
    InBox Circle n p := by
  obtain ⟨x,y,h⟩ := Nat.Prime.sq_add_sq hp
  exact ⟨x,y,by by_contra! hh; nlinarith [Nat.pow_le_pow_left hh 2],
    by by_contra! hh; nlinarith [Nat.pow_le_pow_left hh 2],h⟩

theorem ellipse_box {n m : ℕ} (lo : n^2 < m) (hi : m < (n+1)^2)
    (hs : IsSquare (-2 : ZMod m)) : InBox Ellipse n m := by
  obtain ⟨x,y,hx,hy,hn,k,hk⟩ := short_norm (d := -2) lo hi (by simpa using hs)
  have hx' := (Nat.pow_le_pow_left hx 2).trans_lt lo
  have hy' := (Nat.pow_le_pow_left hy 2).trans_lt lo
  zify at hx' hy'
  norm_num at hk
  have hpos : 0 < (x:ℤ)^2+2*(y:ℤ)^2 := by
    rcases hn with hx|hy <;> zify at * <;> nlinarith
  have hmpos : 0 < (m:ℤ) := by omega
  have hk1 : k = 1 ∨ k = 2 := by
    by_cases h : k ≤ 0
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hmpos.le h]
    by_cases h : 3 ≤ k
    · nlinarith [mul_le_mul_of_nonneg_left h hmpos.le]
    omega
  rcases hk1 with rfl|rfl
  · exact ⟨x,y,hx,hy,by unfold Ellipse; exact_mod_cast (by linarith : (x:ℤ)^2+2*(y:ℤ)^2=m)⟩
  · have he : x^2+2*y^2=2*m := by exact_mod_cast (by linarith : (x:ℤ)^2+2*(y:ℤ)^2=2*m)
    have hev : 2 ∣ x^2 := by omega
    obtain ⟨a,ha⟩ := Nat.prime_two.dvd_of_dvd_pow hev
    exact ⟨y,a,hy,by omega,by unfold Ellipse; nlinarith [ha]⟩

theorem hyperbola_level {n m x y : ℕ} (lo : n^2 < m) (hx : x ≤ n) (hy : y ≤ n)
    (hn : 0 < x ∨ 0 < y) (hd : (m:ℤ) ∣ (x:ℤ)^2-2*(y:ℤ)^2) : Hyperbola m x y := by
  obtain ⟨k,hk⟩ := hd
  have hx' := (Nat.pow_le_pow_left hx 2).trans_lt lo
  have hy' := (Nat.pow_le_pow_left hy 2).trans_lt lo
  have hne : x^2 ≠ 2*y^2 := by
    by_cases hz : y = 0
    · subst y; simp_all; omega
    · exact prime_times_not_square Nat.prime_two hz
  zify at hx' hy' hne
  have hmpos : (0:ℤ) < m := by omega
  have hk1 : k = -1 := by
    by_cases h : 1 ≤ k
    · nlinarith [mul_le_mul_of_nonneg_left h hmpos.le]
    by_cases h : k ≤ -2
    · nlinarith [mul_le_mul_of_nonneg_left h hmpos.le]
    rcases (show k = -1 ∨ k = 0 by omega) with h|rfl
    · exact h
    · simp only [mul_zero] at hk; exact (hne (by linarith)).elim
  unfold Hyperbola
  exact_mod_cast (by rw [hk1] at hk; linarith : (x:ℤ)^2+m=2*(y:ℤ)^2)

theorem hyperbola_box {n m : ℕ} (lo : n^2 < m) (hi : m < (n+1)^2)
    (hs : IsSquare (2 : ZMod m)) : InBox Hyperbola n m := by
  obtain ⟨x,y,hx,hy,hn,hd⟩ := short_norm (d := 2) lo hi (by simpa using hs)
  exact ⟨x,y,hx,hy,hyperbola_level lo hx hy hn (by simpa using hd)⟩

/-- Every prime in the open square window has a representation in the same n by n
integer box. The residue modulo eight selects which equation to use. -/
theorem cover {n p : ℕ} (pp : p.Prime) (lo : n^2 < p) (hi : p < (n+1)^2) :
    InBox Circle n p ∨ InBox Ellipse n p ∨ InBox Hyperbola n p := by
  let : Fact p.Prime := ⟨pp⟩
  by_cases h4 : p%4 = 3
  · have h₂ : p ≠ 2 := by omega
    by_cases h3 : p%8 = 3
    · exact Or.inr (Or.inl (ellipse_box lo hi ((ZMod.exists_sq_eq_neg_two_iff h₂).mpr (Or.inr h3))))
    · exact Or.inr (Or.inr (hyperbola_box lo hi
        ((ZMod.exists_sq_eq_two_iff h₂).mpr (Or.inr (by omega)))))
  · exact Or.inl (circle_box hi h4)

#print axioms cover
end LocalGoldbach.ConicBox
