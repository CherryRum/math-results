import Conjectures.Goldbach.LocalLegendreRunQuarterPower

/-! One subset of columns keeps at least half of any weighted collection of row witnesses. -/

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

variable {ι : Type*} {J : Finset ℕ} {S : Finset ι}

def hit (v : ℕ → ℂ) (V w : ℝ) (A : Finset ℕ) :=
  if V ≤ ‖∑ j ∈ A, v j‖ then w else 0

theorem half (v : ℕ → ℂ) (V w : ℝ) (hw : 0 ≤ w) {j : ℕ} (m : j ∈ J)
    (e : 2*V ≤ ‖v j‖) :
    ∑ _A ∈ J.powerset, w ≤ 2 * ∑ A ∈ J.powerset, hit v V w A := by
  rw [← insert_erase m, sum_powerset_insert (notMem_erase _ _),
    sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro A a
  have f : j ∉ A := fun r => notMem_erase _ _ (mem_powerset.mp a r)
  have k : V ≤ ‖∑ i ∈ A,v i‖ ∨ V ≤ ‖∑ i ∈ insert j A,v i‖ := by
    rw [sum_insert f]
    have u := norm_sub_le (v j + ∑ i ∈ A,v i) (∑ i ∈ A,v i)
    rw [add_sub_cancel_right] at u
    by_contra! q
    linarith [q.1,q.2]
  unfold hit
  split_ifs <;> first | linarith | tauto

theorem choose_columns (v : ι → ℕ → ℂ) (V w : ι → ℝ)
    (pos : ∀ i ∈ S, 0 ≤ w i) (large : ∀ i ∈ S, ∃ j, 2*V i ≤ ‖v i j‖) :
    ∃ A : Finset ℕ, ∃ U ⊆ S, (∑ i ∈ S, w i) ≤ 2 * ∑ i ∈ U, w i ∧
      ∀ i ∈ U, V i ≤ ‖∑ j ∈ A, v i j‖ := by
  choose! k good using large
  let F (A : Finset ℕ) := ∑ i ∈ S, hit (v i) (V i) (w i) A
  let L := (S.image k).powerset
  obtain ⟨A,_,mx⟩ := exists_max_image L F (powerset_nonempty _)
  refine ⟨A,S.filter (fun i => V i ≤ ‖∑ j ∈ A, v i j‖),filter_subset ..,?_,
    fun _ i => (mem_filter.mp i).2⟩
  rw [sum_filter]
  change (∑ i ∈ S, w i) ≤ 2*F A
  by_contra! g
  have b : ∑ _B ∈ L, (∑ i ∈ S, w i) ≤ ∑ B ∈ L, 2 * F B := by
    unfold F
    rw [sum_comm, ← mul_sum, sum_comm (s := L), mul_sum]
    exact sum_le_sum fun i r => half (v i) (V i) (w i) (pos i r) (mem_image_of_mem k r) (good i r)
  exact (not_lt_of_ge b) (sum_lt_sum_of_nonempty (powerset_nonempty _)
    fun B m => lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mx B m) (by norm_num)) g)

#print axioms half
#print axioms choose_columns
end LocalLegendre.RunShiftGrid
