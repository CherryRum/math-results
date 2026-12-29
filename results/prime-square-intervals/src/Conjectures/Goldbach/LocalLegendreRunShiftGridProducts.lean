import Conjectures.Goldbach.LocalLegendreRunShiftGridFourth

/-! Replicate each product D times before moving it to the D consecutive frequencies that start there. -/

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

abbrev Item := (ℕ × ℕ) × ℕ
def items (l r D : ℕ) : Finset Item := (Icc l r ×ˢ Icc l r) ×ˢ range D
def prod (x : ℕ × ℕ) := x.1*x.2
def size (k : Item) := prod k.1
def place (k : Item) := size k + k.2

variable {l r D : ℕ}

theorem item_facts {k : Item} (x : 1 ≤ l) (m : k ∈ items l r D) :
    1 ≤ size k ∧ l*l ≤ size k ∧ size k ≤ r*r ∧ k.2 < D := by
  obtain ⟨a,b⟩ := mem_product.mp m
  obtain ⟨i,j⟩ := mem_product.mp a
  obtain ⟨s,t⟩ := mem_Icc.mp i
  obtain ⟨u,v⟩ := mem_Icc.mp j
  exact ⟨Nat.mul_pos (x.trans s) (x.trans u),Nat.mul_le_mul s u,Nat.mul_le_mul t v,mem_range.mp b⟩

theorem add_phase {n : ℕ} (p : 1 ≤ n) (u t : ℝ) :
    phase u n * phase t n = phase (u+t) n := by
  have r : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold phase
  rw [←Complex.cpow_add _ _ r,Complex.ofReal_add,add_mul,neg_add]

theorem copy (x : 1 ≤ l) (r D : ℕ) (u t : ℝ) :
    ∑ k ∈ items l r D, phase u (size k)*phase t (size k) =
    (D:ℂ) * (plain l r (u+t))^2 := by
  calc
    _ = ∑ y ∈ Icc l r ×ˢ Icc l r, ∑ _j ∈ range D,phase (u+t) (prod y) := by
      rw [←sum_product']
      exact sum_congr rfl fun k m => add_phase (item_facts x m).1 u t
    _ = _ := by
      simp only [sum_const,card_range,nsmul_eq_mul,←mul_sum,plain,sq]
      rw [sum_mul_sum]
      congr 1
      simp only [sum_product,prod,phase_product]

theorem copied (x : 1 ≤ l) (r D : ℕ) (u W : ℝ) :
    (D:ℝ)^2 * fourth u W l r =
    ∑ j ∈ range (⌊W⌋₊+1), ‖∑ k ∈ items l r D, phase u (size k)*phase j (size k)‖^2 := by
  unfold fourth
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [copy x,norm_mul,Complex.norm_natCast,norm_pow,mul_pow,←pow_mul]

#print axioms item_facts
#print axioms add_phase
#print axioms copy
#print axioms copied
end LocalLegendre.RunShiftGrid
