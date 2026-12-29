module

public import ConjectureLab.LehmerTotient.Structure
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary descent on x² = 1 + 2y². We keep track of which sign of
the norm is taken by the square root, and do not assume a fundamental unit. -/

@[expose] public section
namespace ConjectureLab.LehmerTotient.PellCut

theorem coprime_squares {a b c : ℕ} (hc : a.Coprime b) (he : a*b = c^2) :
    ∃ u v : ℕ, a = u^2 ∧ b = v^2 ∧ c = u*v := by
  have hg : IsUnit (gcd a b) := by
    change IsUnit (Nat.gcd a b)
    rw [hc.gcd_eq_one]
    exact isUnit_one
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow hg he
  rw [gcd_comm] at hg
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow hg ((mul_comm b a).trans he)
  rw [hu,hv,← mul_pow] at he
  exact ⟨u,v,hu,hv,le_antisymm
    ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp he.ge)
    ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp he.le)⟩

private theorem parity {x y : ℕ} (he : x^2 = 2*y^2+1) : Odd x ∧ Even y := by
  have hm := congrArg (· % 4) he
  have hh (a : ℕ) : a^2 % 4 = a%2 := by
    rw [Nat.pow_mod]
    rcases (show a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 by omega) with h|h|h|h <;>
      rw [h] <;> omega
  change x^2 % 4 = (2*y^2+1)%4 at hm
  rw [Nat.odd_iff,Nat.even_iff]
  have := hh x
  have := hh y
  omega

/-- Every positive solution has a square root a + b√2 with norm either
one or minus one. The negative case forces 3 ∣ x and b odd. -/
theorem half {x y : ℕ} (hy : 0 < y) (he : x^2 = 2*y^2+1) :
    ∃ a b : ℕ, 0 < b ∧ b < y ∧ Odd a ∧ x = a^2+2*b^2 ∧ y = 2*a*b ∧
      (a^2 = 2*b^2+1 ∨ (a^2+1 = 2*b^2 ∧ Odd b ∧ 3 ∣ x)) := by
  obtain ⟨⟨t,rfl⟩,⟨u,rfl⟩⟩ := parity he
  have ht : t*(t+1) = 2*u^2 := by nlinarith
  have hc : t.Coprime (t+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  rcases Nat.even_or_odd t with ⟨v,hv⟩|⟨v,hv⟩
  · have hvc : v.Coprime (t+1) := hc.of_dvd_left (by rw [hv]; exact dvd_add (dvd_refl _) (dvd_refl _))
    obtain ⟨b,a,hb,ha,hu⟩ := coprime_squares hvc (by nlinarith : v*(t+1) = u^2)
    have ha' : a^2 = 2*b^2+1 := by omega
    have ha0 := (parity ha').1
    have hb0 : 0 < b := by by_contra! h; rw [show b = 0 by omega,zero_mul] at hu; omega
    have ha1 : 1 ≤ a := by have := Nat.odd_iff.mp ha0; omega
    have hl := Nat.mul_le_mul_left b ha1
    refine ⟨a,b,hb0,by nlinarith,ha0,by omega,by nlinarith,.inl ha'⟩
  have hvc : t.Coprime (v+1) := hc.of_dvd_right ⟨2,by omega⟩
  obtain ⟨a,b,ha,hb,hu⟩ := coprime_squares hvc (by nlinarith : t*(v+1) = u^2)
  have ha' : a^2+1 = 2*b^2 := by omega
  have ha0 : Odd a := by
    rw [Nat.odd_iff]
    have hm : a^2 % 2 = a % 2 := by
      rw [Nat.pow_mod]
      rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h|h <;> rw [h]
    omega
  have hb0 : Odd b := by
    obtain ⟨w,hw⟩ := ha0
    have hm : b^2 = 2*(w^2+w)+1 := by rw [hw] at ha'; nlinarith
    rw [Nat.odd_iff]
    have hh : b^2 % 2 = b % 2 := by
      rw [Nat.pow_mod]
      rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with h|h <;> rw [h]
    omega
  have h3 : 3 ∣ 2*t+1 := by
    have hh (j : ℕ) : j^2 % 3 = 0 ∨ j^2 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases (show j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 by omega) with h|h|h <;> rw [h] <;> decide
    have := hh a
    have := hh b
    omega
  have ha1 : 1 ≤ a := by have := Nat.odd_iff.mp ha0; omega
  have hb1 : 0 < b := by have := Nat.odd_iff.mp hb0; omega
  have hl := Nat.mul_le_mul_right b ha1
  exact ⟨a,b,hb1,by nlinarith,ha0,by omega,by nlinarith,.inr ⟨ha',hb0,h3⟩⟩

end ConjectureLab.LehmerTotient.PellCut
