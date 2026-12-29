import Conjectures.Goldbach.LocalLegendreRunArcPairsCells
import Conjectures.Goldbach.LocalLegendreRunWidePairsGram

/-! Transfer the weighted kernel inequality by dilating the reference scale. Extra cells beyond the original height are empty. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunArcPairs
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}

def weight (N : ℝ) (Z : Finset ℂ) (f : ℂ → ℝ) (j : ℕ) := ∑ z ∈ cell N Z j, f z

def squareMass (N : ℝ) (Z : Finset ℂ) (f : ℂ → ℝ) :=
  ∑ j ∈ range (count N), (weight N Z f j)^2

theorem weight_nn {f : ℂ → ℝ} (p : ∀ z ∈ Z, 0 ≤ f z) (N : ℝ) (j : ℕ) :
    0 ≤ weight N Z f j := sum_nonneg fun _ i => p _ (mem_filter.mp i).1

theorem gram_le {f : ℂ → ℝ} (n : 1 ≤ N) (p : ∀ z ∈ Z, 0 ≤ f z)
    (h : ∀ z ∈ Z, |z.im| ≤ height N) :
    (∑ z ∈ Z, ∑ y ∈ Z, f z * f y * Locality.kernel (width N) z y) ≤
      16*squareMass N Z f := by
  let R := N^(76/69:ℝ)
  have np := zero_lt_one.trans_le n
  have r : 0 < R := by unfold R;positivity
  have w : RunWidePairs.width R = width N := by
    unfold R RunWidePairs.width width
    rw [←Real.rpow_mul np.le]
    norm_num
  have u : height N ≤ RunWidePairs.height R := by
    unfold R RunWidePairs.height height
    rw [←Real.rpow_mul np.le]
    exact Real.rpow_le_rpow_of_exponent_le n (by norm_num)
  have s : RunWidePairs.step R = step N := by rw [RunWidePairs.step,step,w]
  have idx (x : ℂ) : RunWidePairs.index R x = index N x := by
    rw [RunWidePairs.index,index,s]
  have b := RunWidePairs.gram_le r p (fun x i => (h x i).trans u)
  rw [RunWidePairs.gram,w] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold RunWidePairs.squareMass squareMass
  have c : count N ≤ RunWidePairs.count R := by
    rw [count,RunWidePairs.count,s]
    exact Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right u (step_pos N).le))
  have a : ∀ j, RunWidePairs.weight R Z f j = weight N Z f j := by
    intro j
    simp only [RunWidePairs.weight,weight,RunWidePairs.cell,cell,idx]
  simp_rw [a]
  apply le_of_eq
  symm
  apply sum_subset (range_mono c)
  intro j _ hj
  have e : cell N Z j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z i
    obtain ⟨q,x⟩ := mem_filter.mp i
    exact hj (x ▸ inside N (h z q))
  simp [weight,e]

#print axioms weight_nn
#print axioms gram_le
end LocalLegendre.RunArcPairs
