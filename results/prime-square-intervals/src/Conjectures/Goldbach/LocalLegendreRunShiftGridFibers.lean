import Conjectures.Goldbach.LocalLegendreRunQuarterPower

/-! Use one ordinate per occupied unit bin after the weighted selection. -/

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

def bin (u : ℝ) (z : ℂ) := ⌊z.im-u⌋₊

variable {S U : Finset ℂ} {u W L : ℝ}

theorem locate {z : ℂ} (l : u ≤ z.im) :
    u + bin u z ≤ z.im ∧ z.im ≤ u + bin u z + 1 := by
  unfold bin
  have j := Nat.floor_le (sub_nonneg.mpr l)
  have k := Nat.lt_floor_add_one (z.im-u)
  constructor <;> linarith

theorem collect (b : U ⊆ S) (lo : ∀ z ∈ S, u ≤ z.im)
    (h : ∀ r : ℝ, ((S.filter (fun z => r ≤ z.im ∧ z.im ≤ r+1)).card:ℝ) ≤ L) :
    (U.card:ℝ) ≤ L*(U.image (bin u)).card := by
  have n : 0 ≤ L := (Nat.cast_nonneg _).trans (h 0)
  have w : U.card ≤ ⌊L⌋₊*(U.image (bin u)).card := by
    apply card_le_mul_card_image_of_maps_to (fun z i => mem_image_of_mem (bin u) i)
    intro j _
    apply Nat.le_floor
    apply le_trans _ (h (u+j))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z i
    obtain ⟨k,rfl⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨b k,locate (lo z (b k))⟩
  exact le_trans (by exact_mod_cast w : (U.card:ℝ) ≤ (⌊L⌋₊:ℝ)*(U.image (bin u)).card)
    (mul_le_mul_of_nonneg_right (Nat.floor_le n) (by positivity))

#print axioms locate
#print axioms collect
end LocalLegendre.RunShiftGrid
