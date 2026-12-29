import ConjectureLab.LehmerTotient.PellTotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Which multipliers preserve uniqueness for the Pell-totient equation?
    The first lemma adapts PellOrder.order_obstruction to twice an odd multiple.
    The norm +1 calculation uses PellTotient.classification. -/
namespace Audit.Pell
open ConjectureLab.LehmerTotient.PellCut
set_option maxHeartbeats 1000000
variable {x y m a b : ℕ}

theorem obstruction {m : ℕ} (hm : Odd m) {p x y : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hd : p ∣ x)
    (hy : 0 < y) (he : x^2 = 2*y^2+1) {r : ZMod p} (hr : r^2 = 2) :
    ¬ p-1 ∣ y*2*m := by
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
  have hwy : w^(y*2*m) = 1 := by
    obtain ⟨k,hk⟩ := hdv
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one hn,one_pow]
  rw [pow_mul,pow_mul,hpow,hm.neg_one_pow] at hwy
  have hz : (↑(2:ℕ):ZMod p) = 0 := by
    rw [Nat.cast_ofNat,← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp hwy.symm
  exact hp2.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hz))


theorem four_or_three (g : 3 < x) (ho : Odd x) (p : 3 ∣ x) :
    4 ∣ x.totient ∨ 3 ∣ x.totient := by
  obtain ⟨c,rfl⟩ := p
  by_cases h : 3 ∣ c
  · right
    rw [Nat.totient_mul_of_dvd h]
    exact dvd_mul_right _ _
  left
  rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h]
  have u := Nat.odd_iff.mp ho
  obtain ⟨v,hv⟩ := Nat.totient_even (show 2 < c by omega)
  omega

theorem three_or_eight {u v : ℕ} (hu : 3 < u) (hv : 3 < v)
    (o : Odd u) (p : 3 ∣ u) :
    8 ∣ u.totient*v.totient ∨ 3 ∣ u.totient*v.totient := by
  rcases four_or_three hu o p with h|h
  · left
    obtain ⟨k,hk⟩ := Nat.totient_even (show 2 < v by omega)
    exact Nat.mul_dvd_mul h (show 2 ∣ v.totient by omega)
  exact Or.inr (dvd_mul_of_dvd_left h _)

theorem negative_case (h₄ : ¬4 ∣ m) (h₆ : ¬6 ∣ m)
    (he : x^2 = 2*y^2+1) (hd : x.totient ∣ m*y)
    (ha : Odd a) (hb : Odd b) (hx : x = a^2+2*b^2) (hy : y = 2*a*b)
    (hf : a^2+1 = 2*b^2) (h3 : 3 ∣ x) : x = 3 := by
  by_cases j : b = 1
  · subst b
    omega
  have z := Nat.odd_iff.mp hb
  let u := 2*b-1
  let v := 2*b+1
  have gu : 3 < u := by unfold u;omega
  have gv : 3 < v := by unfold v;omega
  have ou : Odd u := Nat.odd_iff.mpr (by unfold u;omega)
  have ov : Odd v := Nat.odd_iff.mpr (by unfold v;omega)
  have eq : x = u*v := by
    have e : u+1 = 2*b := by unfold u; omega
    have f : v = 2*b+1 := rfl
    nlinarith [congrArg (· * v) e]
  have cp : u.Coprime v := by
    rw [show v = u+2 by unfold u v;omega,Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr ou
  have g : 4 ∣ x.totient := by
    rw [eq,Nat.totient_mul cp]
    obtain ⟨k,hk⟩ := Nat.totient_even (show 2 < u by omega)
    obtain ⟨l,hl⟩ := Nat.totient_even (show 2 < v by omega)
    exact Nat.mul_dvd_mul (show 2 ∣ u.totient by omega) (show 2 ∣ v.totient by omega)
  have j' : 8 ∣ x.totient ∨ 3 ∣ x.totient := by
    rw [eq] at h3
    rw [eq,Nat.totient_mul cp]
    rcases Nat.prime_three.dvd_mul.mp h3 with p|p
    · exact three_or_eight gu gv ou p
    rw [mul_comm]
    exact three_or_eight gv gu ov p
  have e : m*y = 2*(a*b)*m := by rw [hy];ring
  have d : 2 ∣ m := by
    have w := g.trans hd
    rw [e,mul_assoc] at w
    exact (Nat.prime_two.dvd_mul.mp (show 2 ∣ a*b*m by omega)).resolve_left
      (by have := Nat.odd_iff.mp (ha.mul hb); omega)
  rcases j' with h|h
  · have w := h.trans hd
    rw [e,mul_assoc] at w
    have t : 4 ∣ a*b*m := by omega
    exact (h₄ ((Nat.coprime_two_right.mpr (ha.mul hb)).symm.pow_left 2 |>.dvd_of_dvd_mul_left t)).elim
  have p : ¬ 3 ∣ y := by
    rintro ⟨j,rfl⟩
    obtain ⟨k,rfl⟩ := h3
    have f : 3*(3*k^2) = 3*(6*j^2)+1 := by nlinarith
    omega
  have := (Nat.prime_three.dvd_mul.mp (h.trans hd)).resolve_right p
  omega

theorem unique (h₄ : ¬4 ∣ m) (h₆ : ¬6 ∣ m) (hx : 1 < x) (he : x^2 = 2*y^2+1)
    (hd : x.totient ∣ m*y) : x = 3 ∧ y = 2 := by
  have hy : 0 < y := by by_contra! h; nlinarith
  obtain ⟨a,b,_,_,ha,hf,hg,hc⟩ := half hy he
  have ho : Odd x := by
    rw [hf,add_comm]
    exact Even.add_odd (even_two_mul _) (ha.pow)
  rcases hc with h|⟨hf₁,hb,h3⟩
  · obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd hx.ne'
    have hp2 : 2 < p := by
      have := hp.two_le
      have := Nat.odd_iff.mp (ho.of_dvd_nat hpx)
      omega
    have hr : (2*(a:ZMod p))^2 = 2 := by
      have hd' : 2*a^2 = x+1 := by omega
      have ht : (2:ZMod p)*(a:ZMod p)^2 = (x:ZMod p)+1 := by
        simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
          congrArg (fun z : ℕ => (z:ZMod p)) hd'
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hpx,zero_add] at ht
      rw [mul_pow,show (2:ZMod p)^2 = 2*2 by ring,mul_assoc,ht,mul_one]
    have hpφ := (Nat.totient_dvd_of_dvd hpx).trans hd

    rw [Nat.totient_prime hp] at hpφ
    obtain ⟨l,o,w⟩ : ∃ l : ℕ, Odd l ∧ m ∣ 2*l := by
      by_cases d : 2 ∣ m
      · obtain ⟨l,rfl⟩ := d
        exact ⟨l,Nat.odd_iff.mpr (by omega),dvd_refl _⟩
      exact ⟨m,Nat.odd_iff.mpr (by omega),dvd_mul_left _ _⟩
    apply False.elim
    apply obstruction o hp hp2 hpx hy he hr
    rw [mul_assoc,mul_comm y]
    exact hpφ.trans (Nat.mul_dvd_mul w (dvd_refl y))
  have g := negative_case h₄ h₆ he hd ha hb hf hg hf₁ h3
  rw [g] at he
  exact ⟨g,by nlinarith⟩

/-- Uniqueness among x > 1, with natural second coordinate. -/
def Preserves (m : ℕ) : Prop :=
  ∀ x y : ℕ, 1 < x → (x^2 = 2*y^2+1 ∧ x.totient ∣ m*y ↔ x = 3 ∧ y = 2)

theorem example17 (h : 4 ∣ m) : 17^2 = 2*12^2+1 ∧ (17:ℕ).totient ∣ m*12 := by
  refine ⟨by decide,?_⟩
  exact dvd_trans (by decide : (17:ℕ).totient ∣ 4*12) (Nat.mul_dvd_mul h (dvd_refl 12))

theorem example99 (h : 6 ∣ m) : 99^2 = 2*70^2+1 ∧ (99:ℕ).totient ∣ m*70 := by
  refine ⟨by decide,?_⟩
  exact dvd_trans (by decide : (99:ℕ).totient ∣ 6*70) (Nat.mul_dvd_mul h (dvd_refl 70))

/-- Complete classification of all multipliers. -/
theorem classification (m : ℕ) : Preserves m ↔ ¬4 ∣ m ∧ ¬6 ∣ m := by
  constructor
  · intro h
    constructor
    · intro hm
      have := (h 17 12 (by decide)).mp (example17 hm)
      omega
    · intro hm
      have := (h 99 70 (by decide)).mp (example99 hm)
      omega
  rintro ⟨u,v⟩ x y hx
  constructor
  · rintro ⟨he,hd⟩
    exact unique u v hx he hd
  rintro ⟨rfl,rfl⟩
  exact ⟨by decide,dvd_trans (by decide : (3:ℕ).totient ∣ 2) (dvd_mul_left 2 m)⟩

#print axioms obstruction
#print axioms four_or_three
#print axioms three_or_eight
#print axioms negative_case
#print axioms unique
#print axioms example17
#print axioms example99
#print axioms classification
end Audit.Pell
