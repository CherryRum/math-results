module

public import Conjectures.Goldbach.LocalLegendreConicBox

@[expose] public section
namespace LocalGoldbach.ConicBox

/-- Integer vectors, both signs included, on the modular conic in the finite box. -/
def SmallZero (d : ℤ) (n m : ℕ) (x y : ℤ) : Prop :=
  x.natAbs ≤ n ∧ y.natAbs ≤ n ∧ (x ≠ 0 ∨ y ≠ 0) ∧
    (x : ZMod m)^2 = (d : ZMod m)*(y : ZMod m)^2

/-- Every vector has invertible coordinates and has the same slope, up to reflection,
as one fixed vector. All quantified integer points are confined to the box. -/
def OneDirection (d : ℤ) (n m : ℕ) : Prop :=
  ∃ a b : ℤ, SmallZero d n m a b ∧ ∀ x y : ℤ, SmallZero d n m x y →
    IsUnit (x : ZMod m) ∧ IsUnit (y : ZMod m) ∧
    ((x : ZMod m)*b = a*y ∨ (x : ZMod m)*b = -(a*y))

private theorem on_root {n m : ℕ} (hi : m < (n+1)^2) (hm : 0 < m) {d : ℤ}
    {r : ZMod m} (hr : r^2 = (d : ZMod m)) :
    ∃ x y : ℤ, SmallZero d n m x y ∧ (x : ZMod m)=r*y := by
  obtain ⟨x,y,hx,hy,hn,he⟩ := short_vector hi hm r
  exact ⟨x,y,⟨hx,hy,hn,by rw [he,mul_pow,hr]⟩,he⟩

private theorem direction_root {d : ℤ} {n m : ℕ} (hm : 0 < m) (hi : m < (n+1)^2)
    (h : OneDirection d n m) : LegendreConic.SinglePair m d := by
  obtain ⟨a,b,hab,hall⟩ := h
  obtain ⟨ha,hb,_⟩ := hall _ _ hab
  let r := (a : ZMod m) * (↑(hb.unit⁻¹) : ZMod m)
  have he : r*b = (a : ZMod m) := by
    have hinv : (↑(hb.unit⁻¹) : ZMod m)*b=1 := by simpa only [hb.unit_spec] using hb.unit.inv_mul
    dsimp [r]; rw [mul_assoc,hinv,mul_one]
  have hr : r^2=(d : ZMod m) := by
    apply (hb.pow 2).mul_right_cancel
    rw [← mul_pow,he,hab.2.2.2]
  refine ⟨r,ha.mul (hb.unit⁻¹).isUnit,hr,?_⟩
  intro s hs
  obtain ⟨x,y,hxy,hline⟩ := on_root hi hm hs
  obtain ⟨_,hy,hpos|hneg⟩ := hall _ _ hxy
  · left; apply hy.mul_right_cancel; apply hb.mul_right_cancel
    rw [← hline,hpos,← he]; ring
  · right; apply hy.mul_right_cancel; apply hb.mul_right_cancel
    rw [← hline,hneg,← he]; ring

/-- A squared divisor produces a smaller box modulo the cofactor. Scaling a collision
there gives a vector here with both coordinates divisible by the divisor. -/
private theorem direction_squarefree {d : ℤ} {m n : ℕ} (hm : 0 < m) (hi : m < (n+1)^2)
    (h : OneDirection d n m) : Squarefree m := by
  obtain ⟨r,_,hr,_⟩ := direction_root hm hi h
  apply Nat.squarefree_iff_prime_squarefree.mpr
  rintro q hq ⟨k,hk⟩
  have hkpos : 0 < k := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hk; omega
  have dvdM : k ∣ m := ⟨q*q,by rw [hk]; ring⟩
  let f := ZMod.castHom dvdM (ZMod k)
  have hr' : (f r)^2=(d:ZMod k) := by rw [← map_pow,hr,map_intCast]
  obtain ⟨x,y,hxy,_⟩ := on_root (Nat.lt_succ_sqrt' k) hkpos hr'
  have hside : q*k.sqrt ≤ n := by
    have hb := Nat.mul_le_mul_left (q^2) (Nat.sqrt_le' k)
    have he : q^2*k = m := by rw [hk]; ring
    rw [he,←mul_pow] at hb
    by_contra! hh
    exact (not_lt_of_ge hb) (hi.trans_le (Nat.pow_le_pow_left hh 2))
  have bound (a : ℤ) (ha : a.natAbs ≤ k.sqrt) : ((q:ℤ)*a).natAbs ≤ n := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using (Nat.mul_le_mul_left q ha).trans hside
  have hd : (k:ℤ) ∣ x^2-d*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast; rw [hxy.2.2.2,sub_self]
  obtain ⟨t,ht⟩ := hd
  have hd' : (m:ℤ) ∣ ((q:ℤ)*x)^2-d*((q:ℤ)*y)^2 := by
    refine ⟨t,?_⟩
    rw [hk]; push_cast
    linear_combination (q:ℤ)^2 * ht
  have hs : SmallZero d n m (q*x) (q*y) := by
    refine ⟨bound _ hxy.1,bound _ hxy.2.1,?_,?_⟩
    · rcases hxy.2.2.1 with h|h
      · exact Or.inl (mul_ne_zero (by exact_mod_cast hq.ne_zero) h)
      · exact Or.inr (mul_ne_zero (by exact_mod_cast hq.ne_zero) h)
    · have he := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd'
      push_cast at he ⊢
      linear_combination he
  obtain ⟨_,_,_,hall⟩ := h
  have hx := (hall _ _ hs).1
  push_cast at hx
  have hu : IsUnit (q : ZMod m) := isUnit_of_mul_isUnit_left hx
  have hqm : q ∣ m := ⟨q*k,by rw [hk]; ring⟩
  have hc : q.gcd m = 1 := (ZMod.isUnit_iff_coprime ..).mp hu
  exact hq.not_dvd_one (hc ▸ Nat.dvd_gcd (dvd_refl q) hqm)

private theorem prime_direction {d : ℤ} {n p : ℕ} (hp : p.Prime)
    (lo : n^2 < p) (hi : p < (n+1)^2) (h : LegendreConic.SinglePair p d) :
    OneDirection d n p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hu,hr,hall⟩ := h
  obtain ⟨a,b,hab,he⟩ := on_root hi hp.pos hr
  refine ⟨a,b,hab,?_⟩
  intro x y hxy
  have bound (z : ℤ) (hz : z.natAbs ≤ n) (he : (z : ZMod p)=0) : z=0 := by
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he
    have hd' : p ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    by_contra hn
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd'
    have := Nat.le_self_pow (by decide : 2 ≠ 0) n
    omega
  have hsq := hxy.2.2.2
  have hd : (d : ZMod p) ≠ 0 := hr ▸ pow_ne_zero 2 hu.ne_zero
  have hy : (y : ZMod p) ≠ 0 := by
    intro hz
    have hx : (x : ZMod p)=0 := by simpa [hz] using hsq
    exact hxy.2.2.1.elim (fun h => h (bound _ hxy.1 hx)) (fun h => h (bound _ hxy.2.1 hz))
  have hx : (x : ZMod p) ≠ 0 := by
    intro hz
    exact (mul_ne_zero hd (pow_ne_zero 2 hy)) (by simpa [hz] using hsq.symm)
  refine ⟨isUnit_iff_ne_zero.mpr hx,isUnit_iff_ne_zero.mpr hy,?_⟩
  have hroot : ((x : ZMod p)/y)^2 = (d : ZMod p) := by
    rw [div_pow,div_eq_iff (pow_ne_zero 2 hy)]; exact hsq
  rcases hall _ hroot with hs|hs
  · left; rw [he,(div_eq_iff hy).mp hs]; ring
  · right; rw [he,(div_eq_iff hy).mp hs]; ring

/-- Exact finite geometric test in every open square window. The right hand side
uses three conics, finite coordinates, unit tests and two cross products. -/
theorem prime_iff_box_direction {n m : ℕ} (lo : n^2 < m) (hi : m < (n+1)^2)
    (hm : 2 < m) (ho : Odd m) :
    m.Prime ↔ OneDirection (-1) n m ∨ OneDirection (-2) n m ∨ OneDirection 2 n m := by
  constructor
  · intro hp
    rcases LegendreConic.threeConics_of_prime hp hm with h|h|h
    · exact Or.inl (prime_direction hp lo hi h)
    · exact Or.inr (Or.inl (prime_direction hp lo hi h))
    · exact Or.inr (Or.inr (prime_direction hp lo hi h))
  · have good {d : ℤ} (h : OneDirection d n m) : m.Prime :=
      Nat.squarefree_and_prime_pow_iff_prime.mp
        ⟨direction_squarefree (by omega) hi h,
         LegendreConic.primePower_of_singlePair hm ho (direction_root (by omega) hi h)⟩
    rintro (h|h|h) <;> exact good h

#print axioms prime_iff_box_direction
end LocalGoldbach.ConicBox
