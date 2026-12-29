import Conjectures.Goldbach.LocalLegendreRunCurveBoxOrient
import Conjectures.Goldbach.LocalLegendreRunCurveBoxTotal
import Conjectures.Goldbach.LocalLegendreRunCurveBoxQuotient

/-! A finite, unconditional signed correlation bound, with no coprimality condition. -/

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

open RunShiftGrid (prod realPhase Quad corr allPairs factors)

theorem plus_row (p : 1 ≤ l) (i : b ∈ Icc l r) (j : c ∈ Icc l r)
    (t : e ∈ Icc l r) (h : ℕ) (v : ℝ) :
    ∑ d ∈ Icc l r, plus h v ((b,c),(e,d)) = term l r h e v b c := by
  have u := p.trans (mem_Icc.mp t).1
  rw [← quotient u]
  apply sum_congr rfl
  intro d k
  have w : 0 < b*c := Nat.mul_pos (p.trans (mem_Icc.mp i).1) (p.trans (mem_Icc.mp j).1)
  have z : 0 < e*d := Nat.mul_pos u (p.trans (mem_Icc.mp k).1)
  change (if e*d = b*c+h then realPhase v ((b,c),(e,d)) else 0) = _
  by_cases q : e*d = b*c+h
  · rw [ite_eq_left q,ite_eq_left q]
    change (RunShiftGrid.phase v (b*c) * conj (RunShiftGrid.phase v (e*d))).re = _
    rw [as_cos w z,q,tone,angle]
    push_cast
    rfl
  rw [ite_eq_right q,ite_eq_right q]

theorem real_sum (p : 1 ≤ l) (r : ℕ) (x : 0 < h) (v : ℝ) :
    corr l r h v = 2*oneSide l r h v := by
  rw [oriented l r x]
  congr 1
  unfold allPairs factors
  simp only [sum_product]
  unfold oneSide tile
  rw [sum_comm (f := fun e b => ∑ c ∈ Icc l r,term l r h e v b c)]
  apply sum_congr rfl
  intro b i
  rw [sum_comm (f := fun e c => term l r h e v b c)]
  exact sum_congr rfl fun c j => sum_congr rfl fun e k => plus_row p i j k h v

theorem correlation (g : Frame l r M h B v s) :
    corr l r h v ≤ 2 * (2*M/(B:ℝ)) * totalCost l M h B v s := by
  rw [real_sum (g.arc.pos.trans g.arc.low) r g.arc.pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left g.all_strips (by norm_num)

#print axioms plus_row
#print axioms real_sum
#print axioms correlation
end LocalLegendre.RunCurveBox
