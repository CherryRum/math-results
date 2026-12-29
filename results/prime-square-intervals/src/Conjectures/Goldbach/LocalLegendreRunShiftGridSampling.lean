import Conjectures.Goldbach.LocalLegendreRunShiftGridCenter
import AnalyticNumberTheory.PrimeDistribution.DirichletPolynomialSampling

/-! An integer sampling bound for the shifted product grid. -/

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

open Complex (I)

def tax (L P : ℕ) := 9*(2*(L:ℝ)+2*Real.pi*P)*(1+Real.log P)^4

theorem tax_nn (L P : ℕ) : 0 ≤ tax L P :=
  mul_nonneg (by positivity) (by positivity)

theorem sampling (L P : ℕ) (p : 1 ≤ P) (a : ℕ → ℂ) :
    ∑ j ∈ range L, ‖∑ n ∈ Icc 1 P,a n * phase j n‖^2 ≤
      tax L P * ∑ n ∈ Icc 1 P, ‖a n‖^2 := by
  let g := fun j : ℕ => (j:ℂ)*I
  have f (j : ℕ) : (g j).re = 0 ∧ (g j).im = j := by simp [g]
  have inj : Function.Injective g := by
    intro j k h
    exact Nat.cast_injective (R := ℝ) (by rw [← (f j).2,←(f k).2,h])
  let S := (range L).image g
  have r : ∀ z ∈ S, z.re ∈ Set.Icc (0:ℝ) (0+1) := by
    intro z i
    obtain ⟨j,_,rfl⟩ := mem_image.mp i
    simp [(f j).1]
  have t : ∀ z ∈ S, 0 ≤ z.im ∧ z.im < L := by
    intro z i
    obtain ⟨j,k,rfl⟩ := mem_image.mp i
    rw [(f j).2]
    exact ⟨by positivity, Nat.cast_lt.mpr (mem_range.mp k)⟩
  have m (j : ℕ) (_ : j < L) : ((S.filter (fun z => ⌊z.im⌋₊=j)).card:ℝ) ≤ 1 := by
    have b : S.filter (fun z => ⌊z.im⌋₊=j) ⊆ {g j} := by
      intro z e
      obtain ⟨h,s⟩ := mem_filter.mp e
      obtain ⟨k,_,rfl⟩ := mem_image.mp h
      rw [(f k).2,Nat.floor_natCast] at s
      simp [s]
    simpa using Nat.cast_le (α := ℝ) |>.mpr (card_le_card b)
  have h := dirichletPoly_sampling_strip zero_le_one r t m a p
  unfold S at h
  rw [sum_image inj.injOn] at h
  simp only [dirichletPolyEnergy,mul_zero,Real.rpow_zero,mul_one] at h
  unfold phase tax
  simp only [Complex.ofReal_natCast]
  apply h.trans
  exact le_of_eq (by ring)

#print axioms tax_nn
#print axioms sampling
end LocalLegendre.RunShiftGrid
