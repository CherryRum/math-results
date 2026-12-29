import Conjectures.Goldbach.LocalLegendreRunShiftGridGap

/-! A large signed triangular sum forces many positive differences, without a diagonal contribution. -/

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

def good (l r D : ℕ) (u B R : ℝ) (t : ℕ → ℝ) :=
  (range D).filter fun h : ℕ => R ≤ (h:ℝ) ∧ B/4+t h < corr l r h u

theorem many {l r D : ℕ} {u B R C δ : ℝ} (p : 1 ≤ l)
    (z : 0 ≤ B) (w : 1 ≤ R) (c : 0 ≤ C)
    (a : (2*δ)^2*C ≤ B/4) (b : 12*R*C ≤ D*B)
    (t : ℕ → ℝ) (f : ∀ h, 0 ≤ t h) (total : ∑ h ∈ range D, t h ≤ D*B/4)
    (m : ∀ h, ((shell l r h).card:ℝ) ≤ C)
    (s : B*(D:ℝ)^2 < pairSum l r D u δ) :
    R < ((good l r D u B R t).card:ℝ) := by
  let J := good l r D u B R t
  let U := J ∪ range (⌊R⌋₊+1)
  by_contra! k
  have e : (U.card:ℝ) ≤ 3*R := by
    have v := Nat.cast_le (α := ℝ) |>.mpr (card_union_le J (range (⌊R⌋₊+1)))
    rw [card_range,Nat.cast_add,Nat.cast_add,Nat.cast_one] at v
    apply v.trans
    change (J.card:ℝ) ≤ R at k
    linarith [Nat.floor_le (zero_le_one.trans w)]
  have g (h : ℕ) (j : h ∈ range D) :
      corr l r h u ≤ B/4 + t h + (if h ∈ U then C else 0) := by
    have tp := f h
    split
    · exact (corr_le p h u).trans ((m h).trans (le_add_of_nonneg_left (by positivity)))
    next f =>
      rw [add_zero]
      by_contra! d
      have y : R ≤ (h:ℝ) := by
        by_contra! y
        exact f (mem_union.mpr (Or.inr (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor y.le)))))
      exact f (mem_union.mpr (Or.inl (mem_filter.mpr ⟨j,y,d⟩)))
  rw [sum_gaps] at s
  apply (not_le_of_gt s)
  calc
    _ ≤ ∑ h ∈ range D, (D:ℝ)*(B/2 + t h + (if h ∈ U then C else 0)) := by
      apply sum_le_sum
      intro h j
      have v := (mul_le_mul_of_nonneg_left (m h) (sq_nonneg (2*δ))).trans a
      have tp := f h
      have f : 0 ≤ B/2 + t h + (if h ∈ U then C else 0) := by split <;> positivity
      apply (mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (D-h))).trans
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le D h)) f
      linarith [g h j]
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
      have d : (D:ℝ)*B/2 + (∑ j ∈ range D,t j) + 3*R*C ≤ D*B := by linarith
      have h : (( (range D).filter fun h => h ∈ U).card:ℝ) ≤ 3*R :=
        (Nat.cast_le.mpr (card_le_card (fun _ t => (mem_filter.mp t).2))).trans e
      rw [show B*(D:ℝ)^2 = D*(D*B) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right h c]

#print axioms many
end LocalLegendre.RunShiftGrid
