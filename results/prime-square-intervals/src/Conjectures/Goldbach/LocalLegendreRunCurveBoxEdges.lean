import Conjectures.Goldbach.LocalLegendreRunCurveBoxSegment

/-! The only moving endpoints are two thin intervals, including both strict endpoint conventions. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunCurveBox
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {l r h e g q A B a b c D M : ℕ} {X Y : Finset ℕ} {v s : ℝ}

def rim (l r a b h n : ℕ) :=
  (Icc l r).filter fun c => a*c+h < n ∧ n ≤ b*c+h
def core (l r a b e h : ℕ) :=
  (Icc l r).filter fun c => e*l ≤ a*c+h ∧ b*c+h < e*r+1

theorem rim_segment (l r a b h n : ℕ) : segment (rim l r a b h n) := by
  intro x i y j z u v
  obtain ⟨i,_,t⟩ := mem_filter.mp i
  obtain ⟨j,k,_⟩ := mem_filter.mp j
  exact mem_filter.mpr ⟨segment_icc _ _ _ i _ j _ u v,
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left a v) _) k,
    t.trans (Nat.add_le_add_right (Nat.mul_le_mul_left b u) _)⟩

theorem core_segment (l r a b e h : ℕ) : segment (core l r a b e h) := by
  intro x i y j z u v
  obtain ⟨i,t,_⟩ := mem_filter.mp i
  obtain ⟨j,_,k⟩ := mem_filter.mp j
  exact mem_filter.mpr ⟨segment_icc _ _ _ i _ j _ u v,
    t.trans (Nat.add_le_add_right (Nat.mul_le_mul_left a u) _),
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left b v) _) k⟩

theorem rim_bound (n : ℕ) (p : 1 ≤ l) (i : l ≤ a) (v : b ≤ a+B) (m : r ≤ M) :
    ((rim l r a b h n).card:ℝ) ≤ (B:ℝ)*M/l + 1 := by
  rcases (rim l r a b h n).eq_empty_or_nonempty with z|z
  · rw [z,card_empty,Nat.cast_zero]; positivity
  obtain ⟨x,y,t,u,k,w⟩ := endpoints (rim_segment l r a b h n) z
  obtain ⟨j,_,s⟩ := mem_filter.mp t
  have d := (mem_filter.mp u).2.1
  have z₁ := Nat.mul_le_mul_right x v
  rw [Nat.add_mul] at z₁
  have z₂ := Nat.mul_le_mul_left B ((mem_Icc.mp j).2.trans m)
  have g := Nat.mul_le_mul_right (y-x) i
  rw [Nat.mul_sub a] at g
  have c : l*(y-x) ≤ B*M := by omega
  rw [w,Nat.card_Icc,show y+1-x = y-x+1 by omega,Nat.cast_add,Nat.cast_one]
  apply add_le_add_left
  rw [le_div_iff₀ (by exact_mod_cast p : (0:ℝ) < l),mul_comm]
  exact_mod_cast c

#print axioms rim_segment
#print axioms core_segment
#print axioms rim_bound
end LocalLegendre.RunCurveBox
