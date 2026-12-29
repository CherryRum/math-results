import Conjectures.Goldbach.LocalLegendreRunShiftGridTriangle

/-! Split the signed sum by the absolute difference of two products, including zero. -/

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

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)
def gap (w : Quad) := (prod w.1-prod w.2)+(prod w.2-prod w.1)
def allPairs (l r : ℕ) := factors l r ×ˢ factors l r
def shell (l r h : ℕ) := (allPairs l r).filter fun w => gap w = h
def realPhase (u : ℝ) (w : Quad) :=
  (phase u (prod w.1) * conj (phase u (prod w.2))).re
def corr (l r h : ℕ) (u : ℝ) := ∑ w ∈ shell l r h, realPhase u w

theorem sum_gaps (l r D : ℕ) (u δ : ℝ) :
    pairSum l r D u δ = ∑ h ∈ range D, ((D-h:ℕ):ℝ) *
      (corr l r h u + (shell l r h).card*(2*δ)^2) := by
  have f (h : ℕ) :
      corr l r h u + (shell l r h).card*(2*δ)^2 =
      ∑ w ∈ allPairs l r, if gap w=h then realPhase u w + (2*δ)^2 else 0 := by
    rw [←sum_filter,sum_add_distrib,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [f,mul_sum]
  rw [sum_comm]
  unfold pairSum
  rw [←sum_product']
  apply sum_congr rfl
  intro w _
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_range]
  split
  · rfl
  next a =>
    have b : multiplicity D (prod w.1) (prod w.2) = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt a)
    rw [b,Nat.cast_zero,zero_mul]

theorem corr_le {l r : ℕ} (p : 1 ≤ l) (h : ℕ) (u : ℝ) :
    corr l r h u ≤ (shell l r h).card := by
  unfold corr
  apply le_trans (sum_le_card_nsmul (shell l r h) (realPhase u) (1:ℝ) (by
    intro w m
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp m).1
    have t (x : ℕ × ℕ) (v : x ∈ factors l r) : 1 ≤ prod x :=
      Nat.mul_pos (p.trans (mem_Icc.mp (mem_product.mp v).1).1)
        (p.trans (mem_Icc.mp (mem_product.mp v).2).1)
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, Complex.norm_conj,phase_norm (t _ a),phase_norm (t _ b),one_mul]))
  simp

#print axioms sum_gaps
#print axioms corr_le
end LocalLegendre.RunShiftGrid
