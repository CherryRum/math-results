import Conjectures.Goldbach.LocalLegendreRunCurveBoxStrip
import Conjectures.Goldbach.LocalLegendreRunCurveBoxEdges

/-! Replace the two moving inequalities by one full rectangle and two boundary intervals. -/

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

variable {l r h e q A B a b c D M : ℕ} {X Y : Finset ℕ} {v s : ℝ}

def term (l r h e : ℕ) (v : ℝ) (b c : ℕ) :=
  if e*l ≤ b*c+h ∧ b*c+h < e*r+1 then hit e h b c*tone h v b c else 0

def tile (X : Finset ℕ) (l r h e : ℕ) (v : ℝ) :=
  ∑ b ∈ X,∑ c ∈ Icc l r,term l r h e v b c

theorem rows_nn (e h : ℕ) (X : Finset ℕ) (c : ℕ) : 0 ≤ rows e h X c :=
  sum_nonneg fun _ _ => hit_nn ..

theorem term_le (l r h e : ℕ) (v : ℝ) (b c : ℕ) :
    term l r h e v b c ≤ hit e h b c := by
  unfold term
  split
  · exact mul_le_of_le_one_right (hit_nn ..) (Real.cos_le_one _)
  exact hit_nn ..

variable (g : Strip l r M h e B v s X)
include g

theorem Strip.inside (i : a ∈ X) (st : X = Icc a b)
    (w : c ∈ core l r a b e h) :
    ∑ x ∈ X, term l r h e v x c ≤
      rows e h X c*tone h v a c + rows e h X c*(speed l h v*B) := by
  obtain ⟨j,m,u⟩ := mem_filter.mp w
  rw [←mul_add,rows,sum_mul]
  apply sum_le_sum
  intro x k
  obtain ⟨p,q⟩ := mem_Icc.mp (st ▸ k : x ∈ Icc a b)
  have l₀ := m.trans (Nat.add_le_add_right (Nat.mul_le_mul_right c p) h)
  have r₀ := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right c q) h) u
  have z : x ≤ a+B := (spread g.contig i k).le.trans (Nat.add_le_add_left g.small a)
  have d := across g.arc (g.sub k) j (g.sub i) p z
  rw [term,ite_eq_left ⟨l₀,r₀⟩]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp d).2]) (hit_nn ..)

theorem Strip.boundary (i : a ∈ X) (st : X = Icc a b) (j : c ∈ Icc l r) :
    ∑ x ∈ X,term l r h e v x c ≤
      (if c ∈ core l r a b e h then rows e h X c*tone h v a c +
        rows e h X c*(speed l h v*B) else 0) +
      (if c ∈ rim l r a b h (e*l) then rows e h X c else 0) +
      (if c ∈ rim l r a b h (e*r+1) then rows e h X c else 0) := by
  have t := rows_nn e h X c
  by_cases w : c ∈ core l r a b e h
  · rw [ite_eq_left w]
    have k := g.inside i st w
    split_ifs <;> linarith
  rw [ite_eq_right w,zero_add]
  have k : ∑ x ∈ X, term l r h e v x c ≤ rows e h X c :=
    sum_le_sum fun x _ => term_le ..
  by_cases p : c ∈ rim l r a b h (e*l)
  · rw [ite_eq_left p];split <;> linarith
  by_cases q : c ∈ rim l r a b h (e*r+1)
  · rw [ite_eq_left q];split <;> linarith
  rw [ite_eq_right p,ite_eq_right q,zero_add]
  apply sum_nonpos
  intro x u
  obtain ⟨y,z⟩ := mem_Icc.mp (st ▸ u : x ∈ Icc a b)
  unfold term
  split
  next F =>
    simp only [rim,core,mem_filter,j,true_and] at p q w
    have s := Nat.mul_le_mul_right c y
    have v := Nat.mul_le_mul_right c z
    omega
  exact le_rfl

#print axioms rows_nn
#print axioms term_le
#print axioms Strip.inside
#print axioms Strip.boundary
end LocalLegendre.RunCurveBox
