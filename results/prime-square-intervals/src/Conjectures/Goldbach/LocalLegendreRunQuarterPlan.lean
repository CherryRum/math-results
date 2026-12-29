import Conjectures.Goldbach.LocalLegendreRunTwoScalePower

/-! A finite list of power pairs. Small blocks are grouped before choosing consecutive powers. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunQuarter
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def splitRange (p q : ℝ) :=
  5949/4000 ≤ p+q ∧ p+q ≤ 199/100 ∧ 1/100 ≤ q-p ∧ q-p ≤ 511/1000

def equalRange (p q : ℝ) := p=q ∧ 79/100 ≤ p ∧ p ≤ 1983/2000

def plan (a : ℝ) :=
  (∃ k l : ℕ, k ≤ 20000 ∧ l ≤ 20000 ∧ splitRange (k*a) (l*a)) ∨
  (∃ k : ℕ, k ≤ 3 ∧ 79/100 ≤ k*a ∧ (k:ℝ)*a ≤ 1983/2000)

theorem group_small {a : ℝ} (l : 1/20000 ≤ a) (h : a ≤ 28/100) :
    ∃ j : ℕ, j ≤ 2400 ∧ 12/100 ≤ j*a ∧ (j:ℝ)*a ≤ 28/100 := by
  by_cases s : 12/100 ≤ a
  · exact ⟨1,by decide,by simpa using s,by simpa using h⟩
  have u : ∃ j : ℕ, 12/100 ≤ j*a :=
    ⟨2400,by push_cast; linarith⟩
  let j := Nat.find u
  have z := Nat.find_spec u
  change 12/100 ≤ j*a at z
  refine ⟨j,Nat.find_min' u (by push_cast; linarith),z,?_⟩
  have y : 0 < j := Nat.pos_of_ne_zero fun i => by rw [i] at z;norm_num at z
  have w : ¬12/100 ≤ ((j-1:ℕ):ℝ)*a := Nat.find_min u (show j-1 < j by omega)
  rw [Nat.cast_sub y,Nat.cast_one] at w
  linarith

theorem consecutive {x : ℝ} (h : 12/100 ≤ x) (v : x ≤ 28/100) :
    ∃ k : ℕ, k ≤ 6 ∧ splitRange (k*x) ((k+1:ℕ)*x) := by
  by_cases a : x ≤ 15/100
  · refine ⟨6,by decide,?_⟩
    unfold splitRange
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  by_cases b : x ≤ 18/100
  · refine ⟨5,by decide,?_⟩
    unfold splitRange
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  by_cases c : x ≤ 22/100
  · refine ⟨4,by decide,?_⟩
    unfold splitRange
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  refine ⟨3,by decide,?_⟩
  unfold splitRange
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem cover {a : ℝ} (l : 1/20000 ≤ a) (h : a ≤ 511/1000) : plan a := by
  by_cases x : a ≤ 28/100
  · obtain ⟨j,b,s,t⟩ := group_small l x
    obtain ⟨k,m,r⟩ := consecutive s t
    left
    refine ⟨k*j,(k+1)*j,(Nat.mul_le_mul m b).trans (by decide),
      (Nat.mul_le_mul (Nat.succ_le_succ m) b).trans (by decide),?_⟩
    simpa only [Nat.cast_mul,mul_assoc] using r
  by_cases y : a ≤ 3/10
  · right
    refine ⟨3,by decide,?_,?_⟩ <;> push_cast <;> linarith
  by_cases z : a ≤ 397/1000
  · left
    refine ⟨2,3,by decide,by decide,?_⟩
    unfold splitRange
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  by_cases w : a ≤ 1983/4000
  · right
    refine ⟨2,by decide,?_,?_⟩ <;> push_cast <;> linarith
  left
  refine ⟨1,2,by decide,by decide,?_⟩
  unfold splitRange
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

#print axioms group_small
#print axioms consecutive
#print axioms cover
end LocalLegendre.RunQuarter
