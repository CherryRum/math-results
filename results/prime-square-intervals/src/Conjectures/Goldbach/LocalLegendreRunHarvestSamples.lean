import Conjectures.Goldbach.LocalLegendreRunHarvestEstimate

/-! Integer sample sets satisfy the separation hypothesis without thinning. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunHarvest
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

open RunLoop (Samples Level wave Peaks)
open RunFifth (Crowd Thin Failure missing)
open RunFifth.Pairs (height)
open RunShiftGrid (phase phase_norm add_phase)
variable {N : ℝ} {P : ℕ} {J : Finset ℕ} {a : ℕ → ℂ}

def times (J : Finset ℕ) := J.image (fun j : ℕ => (j:ℝ))

theorem length (J : Finset ℕ) : (times J).card = J.card :=
  card_image_of_injective J (Nat.cast_injective (R:=ℝ))

theorem spacing (J : Finset ℕ) : ∀ x ∈ times J, ∀ y ∈ times J, x ≠ y → (1:ℝ) ≤ dist x y := by
  intro x u y v d
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  obtain ⟨j,_,rfl⟩ := mem_image.mp v
  have h : i ≠ j := fun e => d (congrArg (fun x : ℕ => (x:ℝ)) e)
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne h with b|b
  · have r : (i:ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt b)
    exact le_trans (by linarith : (1:ℝ) ≤ -((i:ℝ)-j)) (neg_le_abs _)
  · have r : (j:ℝ)+1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt b)
    exact le_trans (by linarith : (1:ℝ) ≤ (i:ℝ)-j) (le_abs_self _)

theorem samples (h : Estimate) : ∀ᶠ P : ℕ in atTop, ¬Obstruction P := by
  obtain ⟨C,T₀,c,_,g⟩ := h
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually_ge_atTop T₀, absorb C c, eventually_gt_atTop (0:ℕ)]
    with P t₀ b p r
  obtain ⟨a,J,v,m,y,z⟩ := r
  have s : ∀ x ∈ times J, x ∈ Set.Icc 0 (span P) := by
    intro x u
    obtain ⟨j,i,rfl⟩ := mem_image.mp u
    exact ⟨Nat.cast_nonneg _,m j i⟩
  have k : ∀ x ∈ times J, amplitude P ≤ ‖sumAt P a x‖ := by
    intro x u
    obtain ⟨j,i,rfl⟩ := mem_image.mp u
    exact z j i
  have l := g P (amplitude P) (span P) a (times J) p t₀
    (by unfold amplitude; positivity) v (spacing J) s k
  rw [length] at l
  exact not_le.mpr y (l.trans b)

#print axioms length
#print axioms spacing
#print axioms samples
end LocalLegendre.RunHarvest
