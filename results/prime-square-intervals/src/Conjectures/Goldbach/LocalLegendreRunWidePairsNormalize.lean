import Conjectures.Goldbach.LocalLegendreRunWidePairsCells

/-! Normalize a nonnegative measure independently in each cell. Any interval of width W meets at most two of the absolute-height cells. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.RunWidePairs
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}
open LocalLegendre.RunTandem (edge edge_step)

variable {f : ℂ → ℝ}

def weight (N : ℝ) (Z : Finset ℂ) (f : ℂ → ℝ) (j : ℕ) := ∑ z ∈ cell N Z j, f z
def unit (N : ℝ) (Z : Finset ℂ) (f : ℂ → ℝ) (z : ℂ) :=
  f z / weight N Z f (index N z)

theorem adjacent {y z : ℂ} (e : |y.im-z.im| ≤ width N) :
    index N y ≤ index N z + 1 := by
  have a := (in_cell N y).1
  have b := (in_cell N z).2
  have u := (abs_sub_abs_le_abs_sub y.im z.im).trans e
  by_contra! r
  have t : edge (step N) (index N z+1+1) ≤ edge (step N) (index N y) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr r) (step_pos N).le
  rw [edge_step] at t
  linarith only [a,b,u,t,step_ge N]

theorem few {F : Finset ℂ} (e : ∀ y ∈ F, ∀ z ∈ F, |y.im-z.im| ≤ width N) :
    (F.image (index N)).card ≤ 2 := by
  rcases F.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨z,i,d⟩ := exists_min_image F (index N) h
  have q : F.image (index N) ⊆ Icc (index N z) (index N z+1) := by
    intro j l
    obtain ⟨y,r,rfl⟩ := mem_image.mp l
    exact mem_Icc.mpr ⟨d y r,adjacent (e _ r _ i)⟩
  apply (card_le_card q).trans
  rw [Nat.card_Icc]
  omega

theorem weight_nn (p : ∀ z ∈ Z, 0 ≤ f z) (N : ℝ) (j : ℕ) : 0 ≤ weight N Z f j :=
  sum_nonneg fun _ i => p _ (mem_filter.mp i).1

theorem normalized (p : ∀ z ∈ Z, 0 ≤ f z) {F : Finset ℂ}
    (q : F ⊆ Z) (e : ∀ y ∈ F, ∀ z ∈ F, |y.im-z.im| ≤ width N) :
    ∑ z ∈ F, unit N Z f z ≤ 2 := by
  have row (j : ℕ) (_ : j ∈ F.image (index N)) :
      ∑ z ∈ F.filter (fun z => index N z=j), unit N Z f z ≤ 1 := by
    have d : F.filter (fun z => index N z=j) ⊆ cell N Z j := filter_subset_filter _ q
    have h := weight_nn p N j
    apply le_trans _ (show weight N Z f j / weight N Z f j ≤ 1 from div_self_le_one _)
    have b := sum_le_sum_of_subset_of_nonneg (f:=f) d (fun _ i _ => p _ (mem_filter.mp i).1)
    apply le_trans _ (div_le_div_of_nonneg_right b h)
    rw [sum_div]
    exact le_of_eq (sum_congr rfl (fun z i => by rw [unit,(mem_filter.mp i).2]))
  rw [←sum_fiberwise_of_maps_to (fun z i => mem_image_of_mem (index N) (show z ∈ F from i))]
  apply (sum_le_sum row).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast few e

theorem restore (p : ∀ z ∈ Z, 0 ≤ f z) {z : ℂ} (i : z ∈ Z) :
    unit N Z f z * weight N Z f (index N z) = f z := by
  have l : f z ≤ weight N Z f (index N z) :=
    single_le_sum (f:=f) (fun _ e => p _ (mem_filter.mp e).1) (mem_filter.mpr ⟨i,rfl⟩)
  unfold unit
  by_cases a : weight N Z f (index N z) = 0
  · rw [a,mul_zero]
    exact le_antisymm (p z i) (l.trans a.le)
  exact div_mul_cancel₀ _ a

#print axioms adjacent
#print axioms few
#print axioms weight_nn
#print axioms normalized
#print axioms restore
end LocalLegendre.RunWidePairs
