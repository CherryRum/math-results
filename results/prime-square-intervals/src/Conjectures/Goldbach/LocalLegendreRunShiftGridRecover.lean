import Conjectures.Goldbach.LocalLegendreRunShiftGridTaylor
import Conjectures.Goldbach.LocalLegendreRunShiftGridLottery

/-! One common power mask recovers the entire second moment of a finite exponential mixture. -/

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

variable {ι : Type*}

def polys (A : Finset ℕ) (x : ℂ) := ∑ k ∈ A,x^k

theorem powers_close {x : ℂ} {δ : ℝ} (u : ‖x‖ ≤ δ) (v : δ ≤ 1/2) (A : Finset ℕ) :
    ‖polys A x - (if 0 ∈ A then 1 else 0 : ℂ)‖ ≤ 2*δ := by
  have e : polys A x - (if 0 ∈ A then 1 else 0 : ℂ) = ∑ k ∈ A.erase 0, x^k := by
    unfold polys
    split
    next h =>
      rw [←add_sum_erase A _ h,pow_zero]
      abel
    next h => rw [erase_eq_of_notMem h,sub_zero]
  have t := (norm_nonneg x).trans u
  have g := hasSum_geometric_of_lt_one t (show δ < 1 by linarith)
  rw [e]
  apply (norm_sum_le ..).trans
  have a := g.summable.sum_le_tsum (insert 0 (A.erase 0)) (fun j _ => pow_nonneg t j)
  rw [sum_insert (notMem_erase _ _),pow_zero,g.tsum_eq] at a
  apply (sum_le_sum (s := A.erase 0) (fun j _ => (norm_pow x j).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) u j))).trans
  have b : (1-δ)⁻¹ ≤ 1+2*δ := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-δ)]
    nlinarith
  linarith

theorem recover (F : Finset ι) (J : Finset ℕ) (a : ℕ → ι → ℂ) (x : ι → ℂ)
    (z : ℕ → ℂ) (h : ∀ j ∈ J,‖z j‖ ≤ 2) :
    ∃ A : Finset ℕ, ∑ j ∈ J, ‖∑ i ∈ F,a j i*Complex.exp (x i*z j)‖^2 ≤
      648 * ∑ j ∈ J, ‖∑ i ∈ F,a j i * polys A (x i)‖^2 := by
  let V := fun j => ‖∑ i ∈ F,a j i*Complex.exp (x i*z j)‖
  have g := choose_columns (S := J) (fun j => powerSum F (a j) x) (fun j => V j / 18)
    (fun j => (V j)^2) (fun _ _ => sq_nonneg _)
    (fun j e => find_degree F (a j) x (h j e) le_rfl)
  obtain ⟨A,U,b,c,m⟩ := g
  refine ⟨A,c.trans ?_⟩
  let y := fun j => ‖∑ i ∈ F,a j i * polys A (x i)‖^2
  have d : ∑ j ∈ U, (V j)^2 ≤ 324 * ∑ j ∈ U, y j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j e
    have r := m j e
    simp only [powerSum] at r
    rw [sum_comm] at r
    simp only [←mul_sum] at r
    have t := pow_le_pow_left₀ (by unfold V;positivity) r 2
    unfold y polys
    linarith only [t]
  have o : ∑ j ∈ U, y j ≤ ∑ j ∈ J, y j :=
    sum_le_sum_of_subset_of_nonneg b (fun _ _ _ => sq_nonneg _)
  change 2*(∑ j ∈ U, (V j)^2) ≤ 648*∑ j ∈ J, y j
  linarith

#print axioms powers_close
#print axioms recover
end LocalLegendre.RunShiftGrid
