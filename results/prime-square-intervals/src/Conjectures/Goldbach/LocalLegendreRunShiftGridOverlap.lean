import Conjectures.Goldbach.LocalLegendreRunShiftGridPush
import Conjectures.Goldbach.LocalLegendreRunShiftGridProducts

/-! The overlap of two copied frequencies is a triangular weight on their integer difference. -/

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

variable {D l r P : ℕ}
def factors (l r : ℕ) := Icc l r ×ˢ Icc l r
def multiplicity (D x y : ℕ) := D-((x-y)+(y-x))

theorem count_inter {x : ℕ} (p : 1 ≤ x) (a : x+D ≤ P) (y : ℕ) :
    (∑ m ∈ Icc 1 P, if m ∈ Ico x (x+D) ∧ m ∈ Ico y (y+D) then (1:ℝ) else 0) =
      multiplicity D x y := by
  rw [← sum_filter]
  have h : (Icc 1 P).filter (fun m => m ∈ Ico x (x+D) ∧ m ∈ Ico y (y+D)) =
      Ico (max x y) (min (x+D) (y+D)) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_Ico]
    omega
  rw [h,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
  unfold multiplicity
  congr 1
  omega

theorem flatten (b : ℕ → ℂ) (l r D m : ℕ) :
    batch (items l r D) place (fun k => b (size k)) m =
      ∑ x ∈ factors l r, if m ∈ Ico (prod x) (prod x+D) then b (prod x) else 0 := by
  unfold batch items factors
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro x _
  change (∑ i ∈ range D, if prod x+i = m then b (prod x) else 0) = _
  rw [←sum_filter]
  split
  next e =>
    have v := mem_Ico.mp e
    have c : (range D).filter (fun i => prod x+i=m) = {m-prod x} := by
      ext n
      simp only [mem_filter,mem_range,mem_singleton]
      omega
    rw [c,sum_singleton]
  next e =>
    have c : (range D).filter (fun i => prod x+i=m) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n j
      obtain ⟨a,b⟩ := mem_filter.mp j
      have f := mem_range.mp a
      exact e (mem_Ico.mpr ⟨by omega,by omega⟩)
    rw [c,sum_empty]

theorem square (S : Finset (ℕ × ℕ)) (b : ℕ → ℂ) (m D : ℕ) :
    ‖∑ x ∈ S, if m ∈ Ico (prod x) (prod x+D) then b (prod x) else 0‖^2 =
      ∑ x ∈ S,∑ y ∈ S,
        (if m ∈ Ico (prod x) (prod x+D) ∧ m ∈ Ico (prod y) (prod y+D) then (1:ℝ) else 0) *
          (b (prod x)*conj (b (prod y))).re := by
  let f := fun x => if m ∈ Ico (prod x) (prod x+D) then b (prod x) else 0
  have w := congrArg Complex.re (Complex.mul_conj' (∑ x ∈ S,f x))
  rw [map_sum,sum_mul_sum,←Complex.ofReal_pow,Complex.ofReal_re] at w
  rw [← w,Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro y _
  unfold f
  by_cases i : m ∈ Ico (prod x) (prod x+D) <;> by_cases j : m ∈ Ico (prod y) (prod y+D) <;> simp [i,j]

#print axioms count_inter
#print axioms flatten
#print axioms square
end LocalLegendre.RunShiftGrid
