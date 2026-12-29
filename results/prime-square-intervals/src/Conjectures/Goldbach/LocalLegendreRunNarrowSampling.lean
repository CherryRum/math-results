import Conjectures.Goldbach.LocalLegendreAmplifyValues

/-! Transfer strip sampling to an arbitrary translated window without paying for its distance to the origin. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunNarrow
set_option maxHeartbeats 2500000

open Complex (I)

theorem sample {u W K σ : ℝ} {S : Finset ℂ} (a : ℕ → ℂ) {P : ℕ}
    (hP : 1 ≤ P) (hw : 1 ≤ W) (hK : 0 ≤ K)
    (hr : ∀ z ∈ S, z.re ∈ Set.Icc σ (σ+1))
    (ht : ∀ z ∈ S,u ≤ z.im ∧ z.im ≤ u+W)
    (hc : ∀ v : ℝ,((S.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ K) :
    ∑ z ∈ S,‖dirichletPoly a P z‖^2 ≤
      9*K*((4*W+2*π*P)*(1+log P)^4*dirichletPolyEnergy a P σ) := by
  let L := ⌊W⌋₊ + 1
  let f := fun z : ℂ => z-u*I
  let b := fun n : ℕ => a n*(n:ℂ)^(-(u*I))
  have i : Function.Injective f := fun _ _ h => sub_left_inj.mp h
  have im (z : ℂ) : (f z).im = z.im-u := by simp [f]
  have r (y : ℂ) (hy : y ∈ S.image f) : y.re ∈ Set.Icc σ (σ+1) := by
    obtain ⟨z,e,rfl⟩ := mem_image.mp hy
    simpa [f] using hr z e
  have t (y : ℂ) (hy : y ∈ S.image f) : 0 ≤ y.im ∧ y.im < L := by
    obtain ⟨z,e,rfl⟩ := mem_image.mp hy
    rw [im,show (L:ℝ) = ⌊W⌋₊+1 by simp [L]]
    exact ⟨sub_nonneg.mpr (ht z e).1,by linarith [(ht z e).2,Nat.lt_floor_add_one W]⟩
  have c (j : ℕ) (_ : j < L) :
      (((S.image f).filter (fun z => ⌊z.im⌋₊=j)).card:ℝ) ≤ K := by
    apply le_trans _ (hc (u+j))
    apply Nat.cast_le.mpr
    apply le_trans _ (card_image_le (f:=f))
    apply card_le_card
    intro y v
    obtain ⟨h,q⟩ := mem_filter.mp v
    have d := (Nat.floor_eq_iff (t y h).1).mp q
    obtain ⟨z,e,rfl⟩ := mem_image.mp h
    rw [im] at d
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨e,by constructor <;> linarith [d.1,d.2]⟩,rfl⟩
  have eq (z : ℂ) : dirichletPoly b P (f z) = dirichletPoly a P z := by
    apply sum_congr rfl
    intro n j
    have h : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp j).1)
    unfold b f
    rw [mul_assoc,←Complex.cpow_add _ _ h,show -(u*I) + -(z-u*I) = -z by ring]
  have en : dirichletPolyEnergy b P σ = dirichletPolyEnergy a P σ := by
    apply sum_congr rfl
    intro n j
    simp [b,Complex.norm_natCast_cpow_of_pos (mem_Icc.mp j).1]
  have h := dirichletPoly_sampling_strip hK r t c b hP
  rw [sum_image i.injOn,en] at h
  simp only [eq] at h
  have l : (L:ℝ) ≤ 2*W := by
    simp only [L,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (by linarith : 0 ≤ W)]
  have hn : 0 ≤ dirichletPolyEnergy a P σ := sum_nonneg (fun _ _ => by positivity)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hn
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

#print axioms sample
end LocalLegendre.RunNarrow
