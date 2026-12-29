import Conjectures.Goldbach.LocalLegendreRunCurveBoxSegment

/-! Partition the first coordinate into consecutive strips of cardinality at most B. -/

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

def band (l r B j : ℕ) := (Icc l r).filter fun b => b/B = j

theorem cut (l r : ℕ) (p : 0 < B) (j : ℕ) :
    segment (band l r B j) ∧ (band l r B j).card ≤ B := by
  constructor
  · intro a i b u c y z
    obtain ⟨i,t⟩ := mem_filter.mp i
    obtain ⟨u,f⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨segment_icc _ _ _ i _ u _ y z,
      le_antisymm ((Nat.div_le_div_right z).trans_eq f)
        (t.symm.trans_le (Nat.div_le_div_right y))⟩
  have k : band l r B j ⊆ Ico (j*B) ((j+1)*B) := by
    intro a i
    have e := (mem_filter.mp i).2
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le p).mp e.ge,
      (Nat.div_lt_iff_lt_mul p).mp (by omega)⟩
  exact (card_le_card k).trans_eq (by rw [Nat.card_Ico,add_mul,one_mul,Nat.add_sub_cancel_left])

theorem cut_sum (F : ℕ → ℝ) (l r B : ℕ) :
    ∑ b ∈ Icc l r,F b = ∑ j ∈ range (r/B+1), ∑ b ∈ band l r B j,F b := by
  have k (b : ℕ) (i : b ∈ Icc l r) : b/B ∈ range (r/B+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp i).2))
  exact (sum_fiberwise_of_maps_to k F).symm

theorem cut_count (p : 0 < B) (u : B ≤ M) (k : r ≤ M) :
    (((range (r/B+1)).card):ℝ) ≤ 2*M/(B:ℝ) := by
  rw [card_range,le_div_iff₀ (by exact_mod_cast p : (0:ℝ) < B)]
  have t : (r/B+1)*B ≤ 2*M := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self r B
    omega
  exact_mod_cast t

#print axioms cut
#print axioms cut_sum
#print axioms cut_count
end LocalLegendre.RunCurveBox
