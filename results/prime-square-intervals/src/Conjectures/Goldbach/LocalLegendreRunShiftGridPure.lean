import Conjectures.Goldbach.LocalLegendreRunShiftGridPacket
import Conjectures.Goldbach.LocalLegendreRunShiftGridFourth

/-! From the Riesz large values to the short fourth moment of a single unweighted sum on the integer grid. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunShiftGrid
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {X i : ℕ} {Y u W L V σ : ℝ} {S : Finset ℂ}

theorem fits (h : i ∈ Ingham.blocks X ⌊Y⌋₊) (t : X < 2^i) :
    first X i ≤ last Y i := by
  obtain ⟨_,f⟩ := (mem_filter.mp h).2
  unfold first last
  have p : 0 < 2^i := by positivity
  omega

theorem pure (x : 1 ≤ X) (h : first X i ≤ last Y i) (v : 0 ≤ V)
    (box : ∀ z ∈ S, |z.re| ≤ 1 ∧ σ ≤ z.re ∧ u ≤ z.im ∧ z.im ≤ u+W)
    (unit : ∀ r : ℝ, ((S.filter (fun z => r ≤ z.im ∧ z.im ≤ r+1)).card:ℝ) ≤ L)
    (large : ∀ z ∈ S, V ≤ ‖dirichletPoly (coeff X Y i) (edge i) z‖) :
    ∃ b ∈ Icc (first X i) (last Y i), ∃ d ∈ Icc 1 X,
      (S.card:ℝ) * ((edge i:ℝ)^σ * V)^4 ≤
        2*L*(72*X)^4 * fourth u W ((first X i-1)/d+1) (b/d) := by
  have p : 1 ≤ edge i := Nat.one_le_iff_ne_zero.mpr (by unfold edge;positivity)
  obtain ⟨A,J,c,m⟩ := grid p (coeff X Y i) v box unit large
  obtain ⟨b,f,d,g,k⟩ := packet J u A x h
  refine ⟨b,f,d,g,?_⟩
  have r := sum_le_sum (s := J) (fun j t => (m j t).2)
  rw [sum_const,nsmul_eq_mul] at r
  have filter_sum : J.card * ((edge i:ℝ)^σ*V) ≤
      72*X * charge J u (first X i) b d := by linarith
  have w := lift_fourth (by positivity) (fun j t => (m j t).1) filter_sum
  have z : 0 ≤ L := (Nat.cast_nonneg _).trans (unit u)
  apply (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ ((edge i:ℝ)^σ*V)^4)).trans
  rw [mul_assoc (2*L),mul_assoc (2*L)]
  exact mul_le_mul_of_nonneg_left w (by positivity)

#print axioms fits
#print axioms pure
end LocalLegendre.RunShiftGrid
