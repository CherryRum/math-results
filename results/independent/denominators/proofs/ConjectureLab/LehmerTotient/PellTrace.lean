module

public import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Factor the two-part of the trace of a Pell power without a bound
on the exponent. Odd powers preserve the two-part of both neighbours. -/

@[expose] public section
namespace ConjectureLab.LehmerTotient.PellCut
open Pell Solution₁

variable {D : ℤ} (a : Solution₁ D)

theorem double_x (b : Solution₁ D) : (b^2).x = 2*b.x^2-1 := by
  rw [sq,x_mul]
  nlinarith [b.prop]

theorem recurrence (m : ℕ) :
    (a^(m+2)).x = 2*a.x*(a^(m+1)).x - (a^m).x := by
  rw [pow_succ a (m+1),pow_succ a m,x_mul,x_mul,y_mul]
  linear_combination -(a^m).x * a.prop

theorem odd_trace (m : ℕ) :
    (∃ z : ℤ, (a^(2*m)).x = 1+2*(a.x^2-1)*z) ∧
    ∃ w : ℤ, (a^(2*m+1)).x = a.x+2*a.x*(a.x^2-1)*w := by
  induction m with
  | zero =>
    exact ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
  | succ m ih =>
    obtain ⟨⟨z,hz⟩,w,hw⟩ := ih
    have ht : (a^(2*(m+1))).x = 1+2*(a.x^2-1)*(1+2*a.x^2*w-z) := by
      rw [Nat.mul_succ,recurrence,hw,hz]
      ring
    refine ⟨⟨_,ht⟩,⟨2*(1+2*a.x^2*w-z)-w,?_⟩⟩
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega,recurrence,
      show 2*m+1+1 = 2*(m+1) by omega,ht,hw]
    ring

theorem odd_neighbors {m : ℕ} (hm : Odd m) :
    (∃ b : ℤ, Odd b ∧ (a^m).x-1 = (a.x-1)*b) ∧
    (∃ c : ℤ, Odd c ∧ (a^m).x+1 = (a.x+1)*c) ∧
    (∃ f : ℤ, Odd f ∧ (a^m).x = a.x*f) := by
  obtain ⟨i,rfl⟩ := hm
  obtain ⟨w,hw⟩ := (odd_trace a i).2
  rw [hw]
  refine ⟨⟨2*(a.x*(a.x+1)*w)+1,⟨_,rfl⟩,?_⟩,
    ⟨2*(a.x*(a.x-1)*w)+1,⟨_,rfl⟩,?_⟩,⟨2*((a.x^2-1)*w)+1,⟨_,rfl⟩,?_⟩⟩ <;> ring

theorem trace_step (t m : ℕ) :
    (a^(2^(t+1)*m)).x = 2*(a^(2^t*m)).x^2-1 := by
  rw [pow_succ,mul_right_comm, pow_mul, double_x]

theorem even_trace {m : ℕ} (hm : Odd m) (t : ℕ) :
    ∃ w : ℤ, Odd w ∧ (a^(2^(t+1)*m)).x^2-1 =
      2^(2*(t+1))*a.x^2*(a.x^2-1)*w := by
  induction t with
  | zero =>
    obtain ⟨⟨b,hb,hb'⟩,⟨c,hc,hc'⟩,⟨f,hf,hf'⟩⟩ := odd_neighbors a hm
    refine ⟨f^2*(b*c),(hf.pow).mul (hb.mul hc),?_⟩
    have he : (a^m).x^2-1 = (a.x^2-1)*(b*c) := by
      have diff (z : ℤ) : z^2-1 = (z-1)*(z+1) := by ring
      rw [diff,hb',hc',diff]
      ring
    rw [trace_step,pow_zero,one_mul,show (2*(a^m).x^2-1)^2-1 =
      4*(a^m).x^2*((a^m).x^2-1) by ring,he,hf']
    ring
  | succ t ih =>
    obtain ⟨w,hw,hw'⟩ := ih
    have ho : Odd (a^(2^(t+1)*m)).x := by
      rw [trace_step]
      exact ⟨(a^(2^t*m)).x^2-1,by ring⟩
    refine ⟨(a^(2^(t+1)*m)).x^2*w,(ho.pow).mul hw,?_⟩
    rw [trace_step,show 2*(t+1+1) = 2*(t+1)+2 by omega,pow_add (2:ℤ)]
    linear_combination 4*(a^(2^(t+1)*m)).x^2 * hw'

end ConjectureLab.LehmerTotient.PellCut
