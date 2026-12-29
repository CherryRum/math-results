import Conjectures.Goldbach.LocalLegendreRunCurveBoxRectangle
import Conjectures.Goldbach.LocalLegendreRunCurveBoxLip
import Conjectures.Goldbach.LocalLegendreRunCurveBoxAbel
import Conjectures.Goldbach.LocalLegendreRunCurveBoxKusmin

/-! A fixed modulus and a short segment of first coordinates, with the phase frozen in that coordinate. -/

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

structure Strip (l r M h e B : ℕ) (v s : ℝ) (X : Finset ℕ) : Prop where
  arc : Arc l r M h v
  smooth : Smooth M s
  member : e ∈ Icc l r
  stride : h ≤ B
  length : B ≤ l
  sub : X ⊆ Icc l r
  contig : segment X
  small : X.card ≤ B



variable (g : Strip l r M h e B v s X)
include g

theorem Strip.lp : 1 ≤ l := g.arc.pos.trans g.arc.low
theorem Strip.ep : 1 ≤ e := g.lp.trans (mem_Icc.mp g.member).1
theorem Strip.div_bound : (e.divisors.card:ℝ) ≤ s :=
  g.smooth.div _ g.ep ((mem_Icc.mp g.member).2.trans g.arc.high)

theorem Strip.mean_bound : mass e h X ≤ 2*s*B/l :=
  mass_bound g.lp (mem_Icc.mp g.member).1 g.contig g.small g.arc.pos g.stride g.div_bound

theorem Strip.discrepancy (Z : Finset ℕ) (k : segment Z) :
    |∑ c ∈ Z, (rows e h X c - mass e h X)| ≤ error M e h s :=
  all_classes g.smooth g.ep ((mem_Icc.mp g.member).2.trans g.arc.high)
    g.contig (g.small.trans (g.length.trans (mem_Icc.mp g.member).1)) h k

theorem Strip.err_nn : 0 ≤ error M e h s :=
  mul_nonneg (zero_le_one.trans g.smooth.one) (bill_nn ..)

theorem Strip.capacity {R : ℝ} (k : segment Y) (j : (Y.card:ℝ) ≤ R) :
    ∑ c ∈ Y, rows e h X c ≤ R * mass e h X + error M e h s := by
  have m := (abs_le.mp (g.discrepancy Y k)).2
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at m
  linarith [mul_le_mul_of_nonneg_right j (mass_nn e h X)]

theorem Strip.weighted (i : a ∈ X) (k : segment Y) (m : Y ⊆ Icc l r) :
    ∑ c ∈ Y, rows e h X c*tone h v a c ≤
      period M h v * mass e h X + (1+M*speed l h v)*error M e h s := by
  have t := speed_pos g.arc
  have y := abel (f := tone h v a) g.err_nn t.le g.discrepancy
    (l := l) (r := r) (by
      intro j u b
      rw [abs_sub_comm]
      have c := vary g.arc (g.sub i) (mem_Icc.mpr ⟨by omega,b⟩)
        (mem_Icc.mpr ⟨u,by omega⟩) (Nat.le_succ j)
      simpa using c)
    (fun _ => Real.abs_cos_le_one _) k m
  have z := (abs_le.mp y).2
  simp only [sub_mul,sum_sub_distrib,←mul_sum] at z
  have f := (abs_le.mp (first_test g.arc (g.sub i) k m)).2
  have b := mul_le_mul_of_nonneg_left f (mass_nn e h X)
  have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr g.arc.high) t.le
  linarith only [z,b,mul_le_mul_of_nonneg_right w g.err_nn]

#print axioms Strip.lp
#print axioms Strip.ep
#print axioms Strip.div_bound
#print axioms Strip.mean_bound
#print axioms Strip.discrepancy
#print axioms Strip.err_nn
#print axioms Strip.capacity
#print axioms Strip.weighted
end LocalLegendre.RunCurveBox
