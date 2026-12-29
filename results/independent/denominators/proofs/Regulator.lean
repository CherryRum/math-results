import Mathlib.NumberTheory.Pell
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A coarse, fully elementary bound on the least Pell solution via reduced quadratic forms. -/
namespace TotientGap
namespace Forms
open Finset
set_option maxHeartbeats 1600000
variable {D s : ℕ}

@[ext] structure Form (D s : ℕ) where
  p : ℕ
  q : ℕ
  r : ℕ
  disc : p^2 + q*r = D
  small : p ≤ s
  lower : s < p+q
  upper : q ≤ s+p

lemma Form.pos (F : Form D s) : 0 < F.q := by have := F.small; have := F.lower; omega

def Adj (F G : Form D s) : Prop :=
  G.r = F.q ∧ ∃ a : ℕ, 1 ≤ a ∧ a * F.q = F.p + G.p

theorem step (lo : s^2 < D) (hi : D < (s+1)^2) (F : Form D s) :
    ∃ G, Adj F G := by
  let a := (s+F.p)/F.q
  have ha : 1 ≤ a := (Nat.le_div_iff_mul_le F.pos).mpr (by simpa using F.upper)
  have hq : F.q ≤ a * F.q := by simpa using Nat.mul_le_mul_right F.q ha
  have h₁ : a*F.q ≤ s+F.p := by rw [mul_comm]; exact Nat.mul_div_le _ _
  have h₂ : s+F.p < a*F.q+F.q := by
    rw [mul_comm a]
    have h := Nat.div_add_mod (s+F.p) F.q
    change F.q*a + _ = _ at h
    have := Nat.mod_lt (s+F.p) F.pos
    omega
  have h₃ := F.small
  let p := a*F.q-F.p
  have e : a*F.q = F.p+p := by unfold p; omega
  have hp : p ≤ s := by omega
  have hp' : s < p+F.q := by omega
  have h₄ : p^2 < D := lt_of_le_of_lt (Nat.pow_le_pow_left hp 2) lo
  have hd : F.q ∣ D - p^2 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_left F.q (a^2*F.q))).mpr
    have he : D - p^2 + a^2*F.q*F.q = (F.r + 2*a*F.p)*F.q := by
      have hs := congrArg (fun x : ℕ => x^2) e
      have ht := congrArg (fun x : ℕ => 2*F.p*x) e
      nlinarith only [hs,ht,F.disc,Nat.sub_add_cancel h₄.le]
    rw [he]; exact dvd_mul_left _ _
  obtain ⟨q,hq'⟩ := hd
  have hG : p^2 + q*F.q = D := by rw [mul_comm q,←hq']; omega
  have l : s < p+q := by
    by_contra! h
    nlinarith only [hG,lo,Nat.mul_le_mul hq (le_refl q),e,
      Nat.mul_le_mul_right q (show F.p+p ≤ s+p by omega),
      Nat.mul_le_mul_left (s+p) h]
  have u : q ≤ s+p := by
    by_contra! h
    have h' : s+1+p ≤ q := by omega
    nlinarith only [hG,hi,Nat.mul_le_mul_right F.q h',
      Nat.mul_le_mul_left (s+1+p) (show s+1 ≤ p+F.q by omega)]
  exact ⟨⟨p,q,F.q,hG,hp,l,u⟩,rfl,a,ha,e⟩

lemma eq_pair {F G : Form D s} (h : (F.p,F.q) = (G.p,G.q)) : F = G := by
  obtain ⟨e,f⟩ := Prod.mk.inj h
  have u := F.disc
  rw [e,f] at u
  exact Form.ext e f (Nat.eq_of_mul_eq_mul_left G.pos (Nat.add_left_cancel (u.trans G.disc.symm)))

lemma backward {F G H : Form D s} (f : Adj F H) (g : Adj G H) : F = G := by
  obtain ⟨fq,a,_,ha⟩ := f
  obtain ⟨gq,b,_,hb⟩ := g
  have h := fq.symm.trans gq
  rw [← h] at hb
  have := F.small
  have := F.lower
  have := G.small
  have := G.lower
  rcases lt_trichotomy a b with e|e|e
  · have u := Nat.mul_le_mul_right F.q (show a+1 ≤ b by omega)
    rw [Nat.succ_mul] at u
    omega
  · rw [e,hb] at ha
    exact eq_pair (Prod.ext (Nat.add_right_cancel ha.symm) h)
  · have u := Nat.mul_le_mul_right F.q (show b+1 ≤ a by omega)
    rw [Nat.succ_mul] at u
    omega

lemma period (f : ℕ → Form D s) (ad : ∀ i, Adj (f i) (f (i+1))) (hs : 0 < s) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 6*s^2 ∧ f k = f 0 := by
  have cancel (i j : ℕ) (e : i < j) (h : f i = f j) :
      ∃ k, 0 < k ∧ k ≤ j ∧ f k = f 0 := by
    induction i generalizing j with
    | zero => exact ⟨j,e,le_rfl,h.symm⟩
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        have a := ad i
        rw [h] at a
        obtain ⟨k,u,v,w⟩ := ih j (by omega) (backward a (ad j))
        exact ⟨k,u,by omega,w⟩
  have hc : ((range (s+1)) ×ˢ (range (2*s+1))).card < (range (6*s^2+1)).card := by
    simp only [card_product,card_range]
    nlinarith
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
      (f := fun i => ((f i).p,(f i).q)) (by
        intro i _
        have := (f i).small
        have := (f i).upper
        change ((f i).p,(f i).q) ∈ _
        exact mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩)
  replace hi := mem_range.mp hi
  replace hj := mem_range.mp hj
  rcases hne.lt_or_gt with e|e
  · obtain ⟨k,u,v,w⟩ := cancel i j e (eq_pair he)
    exact ⟨k,u,by omega,w⟩
  obtain ⟨k,u,v,w⟩ := cancel j i e (eq_pair he.symm)
  exact ⟨k,u,by omega,w⟩

def value (F : Form D s) (y z : ℕ) : ℤ :=
  (F.q:ℤ)*z^2+2*F.p*y*z-F.r*y^2

lemma flip {F G : Form D s} {a : ℕ} (r : G.r = F.q) (e : a*F.q = F.p+G.p) (y z : ℕ) :
    value G (a*y+z) y = -value F y z := by
  have u : G.q + a*G.p = F.r + a*F.p := by
    apply Nat.eq_of_mul_eq_mul_left F.pos
    have h := G.disc
    rw [r] at h
    nlinarith only [F.disc,h,congrArg (· * G.p) e,congrArg (· * F.p) e]
  have h₁ : (a:ℤ)*F.q = F.p+(G.p:ℤ) := by exact_mod_cast e
  have h₂ : (G.q:ℤ)+a*G.p = (F.r:ℤ)+a*F.p := by exact_mod_cast u
  unfold value
  rw [r]
  push_cast
  linear_combination (y:ℤ)^2*h₂ - ((a:ℤ)*y^2+2*y*z)*h₁

theorem witness (hs : 0 < s) (lo : s^2 < D) (hi : D < (s+1)^2) :
    ∃ x y : ℕ, 1 < x ∧ x^2 = D*y^2+1 ∧ x ≤ 2^(26*s^3) := by
  let B : Form D s := ⟨s,1,D-s^2,by rw [one_mul];omega,le_rfl,by omega,by omega⟩
  choose T hT using step lo hi
  let f (i : ℕ) := T^[i] B
  have fs (i : ℕ) : f (i+1) = T (f i) := Function.iterate_succ_apply' T i B
  have ad (i : ℕ) : Adj (f i) (f (i+1)) := by rw [fs]; exact hT _
  obtain ⟨k,hk,hb,he⟩ := period f ad hs
  have he' : f (k+k) = B := by
    change f k = B at he
    change T^[k+k] B = B
    rw [Function.iterate_add_apply,show T^[k] B = B from he]
    exact he
  have iter (i : ℕ) : ∃ y z : ℕ, 0 < y+z ∧ (0 < i → 0 < y) ∧
      y+z ≤ 2^(2*s*i) ∧ value (f i) y z = (-1:ℤ)^i := by
    induction i with
    | zero =>
      exact ⟨0,1,by decide,by omega,by simp,by change value B 0 1 = _; simp [value,B]⟩
    | succ i ih =>
      obtain ⟨y,z,h,_,u,v⟩ := ih
      obtain ⟨r,a,ha,e⟩ := ad i
      have h₁ : a ≤ 2*s := by
        have t := Nat.mul_le_mul_left a (f i).pos
        have := (f i).small
        have := (f (i+1)).small
        change a * 1 ≤ _ at t
        rw [mul_one] at t
        omega
      have h₂ : y ≤ a*y := by simpa using Nat.mul_le_mul_right y ha
      refine ⟨a*y+z,y,by omega,fun _ => by omega,?_,?_⟩
      · rw [Nat.mul_succ,pow_add,mul_comm (2^_)]
        have hx : a+1 ≤ 2^(2*s) := le_trans (Nat.succ_le_succ h₁) Nat.lt_two_pow_self
        exact le_trans (show a*y+z+y ≤ (a+1)*(y+z) by nlinarith) (Nat.mul_le_mul hx u)
      · rw [flip r e,v,pow_succ];ring
  obtain ⟨y,z,_,hy,u,v⟩ := iter (k+k)
  replace hy := hy (by omega)
  rw [he',pow_add,←sq,←pow_mul,mul_comm k,pow_mul,neg_one_sq,one_pow] at v
  let x := s*y+z
  have sol : x^2 = D*y^2+1 := by
    change (1:ℤ)*z^2+2*s*y*z-((↑(D-s^2)):ℤ)*y^2 = 1 at v
    rw [Nat.cast_sub lo.le,Nat.cast_pow] at v
    unfold x
    zify
    linear_combination v
  have h₁ : 1 < x := by nlinarith [Nat.mul_le_mul (show 1 ≤ D by omega) (show 1 ≤ y^2 by nlinarith)]
  refine ⟨x,y,h₁,sol,?_⟩
  have h₂ : s+1 ≤ 2^(2*s) := le_trans (show s+1 ≤ 2*s+1 by omega) Nat.lt_two_pow_self
  calc
    x ≤ (s+1)*(y+z) := by unfold x; nlinarith
    _ ≤ 2^(2*s)*2^(2*s*(k+k)) := Nat.mul_le_mul h₂ u
    _ ≤ 2^(26*s^3) := by
      rw [←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith [Nat.mul_le_mul_left s hb,Nat.le_self_pow (by decide : 3 ≠ 0) s]

end Forms
end TotientGap
