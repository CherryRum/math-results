import Conjectures.Goldbach.LocalLegendreRunShiftGridOverlap
import Conjectures.Goldbach.LocalLegendreRunShiftGridSlide

/-! Exact conversion to close products, with a real part rather than an absolute value inside the sum. -/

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

variable {l r D P : ℕ}

theorem collapse (p : 1 ≤ l) (a : r*r+D ≤ P) (b : ℕ → ℂ) :
    (∑ m ∈ Icc 1 P, ‖batch (items l r D) place (fun k => b (size k)) m‖^2) =
    ∑ x ∈ factors l r, ∑ y ∈ factors l r,
      (multiplicity D (prod x) (prod y):ℝ) * (b (prod x)*conj (b (prod y))).re := by
  simp_rw [flatten, square]
  rw [sum_comm]
  apply sum_congr rfl
  intro x i
  rw [sum_comm]
  obtain ⟨e,f⟩ := mem_product.mp i
  obtain ⟨g,h⟩ := mem_Icc.mp e
  obtain ⟨m,n⟩ := mem_Icc.mp f
  have v : 1 ≤ prod x := Nat.mul_pos (p.trans g) (p.trans m)
  have w : prod x+D ≤ P := (Nat.add_le_add_right (Nat.mul_le_mul h n) D).trans a
  apply sum_congr rfl
  intro y _
  rw [← sum_mul,count_inter v w]

def pairSum (l r D : ℕ) (u δ : ℝ) :=
  ∑ x ∈ factors l r, ∑ y ∈ factors l r, (multiplicity D (prod x) (prod y):ℝ) *
    ((phase u (prod x) * conj (phase u (prod y))).re + (2*δ)^2)

theorem exact_pairs (p : 1 ≤ l) (a : r*r+D ≤ P) (u δ : ℝ) :
    sliding l r D P u δ = pairSum l r D u δ := by
  unfold sliding energy
  rw [sum_add_distrib,collapse p a (phase u)]
  have k := collapse p a (fun _ => 1)
  simp only [batch,sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast,map_one,
    Complex.one_re] at k
  simp only [mul_pow]
  rw [←mul_sum,k]
  simp only [pairSum,mul_add,sum_add_distrib,sum_mul,mul_pow,mul_comm ((2:ℝ)^2*δ^2)]

#print axioms collapse
#print axioms exact_pairs
end LocalLegendre.RunShiftGrid
