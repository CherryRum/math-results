module

public import ConjectureLab.LehmerTotient.PellHalf
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Descent for a Pell solution whose second coordinate would annihilate
the units modulo a divisor of the first coordinate. -/

@[expose] public section
namespace ConjectureLab.LehmerTotient.PellCut

/-- Over every commutative ring where 2 has a specified square root,
an odd power of the positive Pell unit is a y-th power. -/
theorem odd_power {R : Type*} [CommRing R] {r : R} (hr : r^2 = 2)
    {x y : ℕ} (hy : 0 < y) (he : x^2 = 2*y^2+1) :
    ∃ (j : ℕ) (w : R), Odd j ∧ ((x:R)+y*r)^j = w^y := by
  induction y using Nat.strong_induction_on generalizing x with
  | ind y ih =>
    obtain ⟨a,b,hb,hby,ha,hx,hy',hn⟩ := half hy he
    have hroot : (x:R)+y*r = ((a:R)+b*r)^2 := by
      rw [hx,hy']
      push_cast
      linear_combination -(b:R)^2 * hr
    rcases hn with h|⟨_,ho,_⟩
    · obtain ⟨j,w,hj,hw⟩ := ih b hby hb h
      refine ⟨j*a,w,hj.mul ha,?_⟩
      rw [hroot,← pow_mul,show 2*(j*a) = j*(2*a) by ring,pow_mul,hw,← pow_mul,
        mul_comm b,← hy']
    refine ⟨a*b,(a:R)+b*r,ha.mul ho,?_⟩
    rw [hroot,← pow_mul,← mul_assoc,← hy']

/-- If 2 is a square modulo a prime divisor p of x, the necessary
congruence p - 1 ∣ y is impossible. -/
theorem order_obstruction {p x y : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hd : p ∣ x)
    (hy : 0 < y) (he : x^2 = 2*y^2+1) {r : ZMod p} (hr : r^2 = 2) :
    ¬ p-1 ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  intro hdv
  obtain ⟨j,w,hj,hw⟩ := odd_power hr hy he
  have hx : (x:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have he' : (x:ZMod p)^2 = 2*(y:ZMod p)^2+1 := by
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
      congrArg (fun z : ℕ => (z:ZMod p)) he
  have hs : ((x:ZMod p)+y*r)^2 = -1 := by
    rw [hx,zero_add,mul_pow,hr,mul_comm]
    rw [hx,zero_pow (by decide : 2 ≠ 0)] at he'
    exact eq_neg_of_add_eq_zero_left he'.symm
  have hpow : (w^y)^2 = -1 := by
    rw [← hw,← pow_mul,mul_comm j,pow_mul,hs,hj.neg_one_pow]
  have hn : w ≠ 0 := by
    intro hz
    rw [hz,zero_pow hy.ne',zero_pow (by decide : 2 ≠ 0)] at hpow
    exact (neg_ne_zero.mpr one_ne_zero) hpow.symm
  have hwy : w^y = 1 := by
    obtain ⟨m,hm⟩ := hdv
    rw [hm,pow_mul,ZMod.pow_card_sub_one_eq_one hn,one_pow]
  rw [hwy,one_pow] at hpow
  have hz : (↑(2:ℕ):ZMod p) = 0 := by
    rw [Nat.cast_ofNat,← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp hpow
  exact hp2.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hz))

/-- When the square root has norm +1, every odd prime divisor of x
admits the square root 2a of 2. -/
theorem prime_obstruction {p x y : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hd : p ∣ x)
    (hy : 0 < y) (he : x^2 = 2*y^2+1) (h3 : ¬ 3 ∣ x) : ¬ p-1 ∣ y := by
  obtain ⟨a,b,_,_,_,hx,_,hn⟩ := half hy he
  rcases hn with h|h
  · apply order_obstruction hp hp2 hd hy he (r := 2*(a:ZMod p))
    have ht : (2:ZMod p)*(a:ZMod p)^2 = (x:ZMod p)+1 := by
      simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
        congrArg (fun z : ℕ => (z:ZMod p)) (by omega : 2*a^2 = x+1)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add] at ht
    linear_combination 2*ht
  exact (h3 h.2.2).elim

end ConjectureLab.LehmerTotient.PellCut
