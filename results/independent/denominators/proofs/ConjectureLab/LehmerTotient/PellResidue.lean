module

public import ConjectureLab.LehmerTotient.PellTrace
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.CharP.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two possible residue classes of primes in the first coordinate
of a Pell power. Frobenius permutes the roots of the trace quadratic. -/

@[expose] public section
namespace ConjectureLab.LehmerTotient.PellCut
open Pell Solution₁

theorem root_period {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : 0 < p) {x : ℤ} {z : F} (hz : z^2+1 = 2*(x:F)*z) :
    z^(p-1) = 1 ∨ z^(p+1) = 1 := by
  have h0 : z ≠ 0 := by intro h; simp [h] at hz
  have he : (z^p)^2+1 = 2*(x:F)*z^p := by
    have hf := congrArg (frobenius F p) hz
    rw [map_add,map_one,map_pow,map_mul,map_mul,map_ofNat,map_intCast,frobenius_def] at hf
    exact hf
  have hm : (z^p-z)*(z*z^p-1) = 0 := by
    linear_combination z*he - z^p*hz
  rcases mul_eq_zero.mp hm with h|h
  · left
    apply mul_right_cancel₀ h0
    rw [← pow_succ,Nat.sub_add_cancel hp,one_mul]
    exact sub_eq_zero.mp h
  right
  rw [pow_succ']
  exact sub_eq_zero.mp h

private theorem orbit_power {F : Type*} [Field F] {z : F} {D : ℤ} (a : Solution₁ D)
    (m : ℕ) (hz : z^2+1 = 2*((a^m).x:F)*z) (t : ℕ) :
    (z^(2^t))^2+1 = 2*((a^(2^t*m)).x:F)*z^(2^t) := by
  induction t with
  | zero => simpa using hz
  | succ t ih =>
    rw [trace_step,pow_succ 2 t,pow_mul]
    push_cast
    linear_combination ( (z^(2^t))^2+1 + 2*((a^(2^t*m)).x:F)*z^(2^t) )*ih

theorem residue {D : ℤ} (a : Solution₁ D) {p t m : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hd : (p:ℤ) ∣ (a^(2^t*m)).x) :
    2^(t+2) ∣ p-1 ∨ 2^(t+2) ∣ p+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  let x : F := (a^m).x
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (x^2-1) (by decide : 0 < 2)
  let z := x+r
  have hz : z^2+1 = 2*((a^m).x:F)*z := by
    change (x+r)^2+1 = 2*x*(x+r)
    linear_combination hr
  have hs := orbit_power a m hz t
  have hzero : ((a^(2^t*m)).x:F) = 0 := by
    obtain ⟨b,hb⟩ := hd
    rw [hb,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero F p,zero_mul]
  rw [hzero,mul_zero,zero_mul,← pow_mul,← pow_succ] at hs
  have hneg : z^(2^(t+1)) = -1 := eq_neg_of_add_eq_zero_left hs
  have hne : z^(2^(t+1)) ≠ 1 := by
    intro he
    rw [he] at hs
    have h2 : (↑(2:ℕ):F) = 0 := by rwa [Nat.cast_ofNat,← one_add_one_eq_two]
    exact hp2.not_ge (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p _).mp h2))
  have hone : z^(2^(t+1+1)) = 1 := by
    rw [pow_succ 2 (t+1),pow_mul,hneg,neg_one_sq]
  rw [← orderOf_eq_prime_pow hne hone]
  exact (root_period (F := F) hp.pos hz).imp orderOf_dvd_of_pow_eq_one orderOf_dvd_of_pow_eq_one

end ConjectureLab.LehmerTotient.PellCut
