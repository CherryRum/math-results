import Conjectures.Goldbach.LocalLegendreRunHarvestBlock

/-! Only one loss exponent in the negative-sign large values inequality is used. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunHarvest
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

open RunLoop (Samples Level wave Peaks)
open RunFifth (Crowd Thin Failure missing)
open RunFifth.Pairs (height)
open RunShiftGrid (phase phase_norm add_phase)
variable {N : ℝ} {P : ℕ} {J : Finset ℕ} {a : ℕ → ℂ}

def cost (P : ℕ) (V T : ℝ) :=
  (P:ℝ)^2 * V^(-2:ℝ) + (P:ℝ)^(18/5:ℝ) * V^(-4:ℝ) + T * (P:ℝ)^(12/5:ℝ) * V^(-4:ℝ)

def Estimate : Prop :=
  ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
    ∀ (P : ℕ) (V T : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      0 < P → T₀ ≤ T → 0 < V → (∀ n, ‖b n‖ ≤ 1) →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → (1:ℝ) ≤ dist x y) →
      (∀ x ∈ W, x ∈ Set.Icc 0 T) →
      (∀ t ∈ W, V ≤ ‖sumAt P b t‖) →
      (W.card:ℝ) ≤ C * T ^ (3/100:ℝ) * cost P V T

theorem cost_bound (p : 1 ≤ (P:ℝ)) :
    cost P (amplitude P) (span P) ≤ 3 * (P:ℝ)^(16/25:ℝ) := by
  have x := zero_lt_one.trans_le p
  have h : (P:ℝ)^(13/25:ℝ) ≤ (P:ℝ)^(16/25:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le p (by norm_num)
  have u : (P:ℝ)^2 * amplitude P^(-2:ℝ) = (P:ℝ)^(13/25:ℝ) := by
    rw [amplitude, ← Real.rpow_mul x.le, ← Real.rpow_natCast, ← Real.rpow_add x]
    norm_num
  have v : (P:ℝ)^(18/5:ℝ) * amplitude P^(-4:ℝ) = (P:ℝ)^(16/25:ℝ) := by
    rw [amplitude, ← Real.rpow_mul x.le, ← Real.rpow_add x]
    norm_num
  have w : span P * (P:ℝ)^(12/5:ℝ) = (P:ℝ)^(18/5:ℝ) := by
    rw [span, ← Real.rpow_add x]
    norm_num
  rw [cost,u,w,v]
  linarith

theorem absorb (C : ℝ) (c : 0 < C) :
    ∀ᶠ P : ℕ in atTop, C * span P^(3/100:ℝ) * cost P (amplitude P) (span P) ≤ limit P := by
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/250)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually_ge_atTop (3*C),eventually_ge_atTop (1:ℕ)] with P h p
  have x : 1 ≤ (P:ℝ) := by exact_mod_cast p
  have y := zero_lt_one.trans_le x
  have s : 0 < span P := by unfold span; positivity
  change 3*C ≤ (P:ℝ)^(1/250:ℝ) at h
  calc
    _ ≤ C * span P^(3/100:ℝ) * (3 * (P:ℝ)^(16/25:ℝ)) :=
      mul_le_mul_of_nonneg_left (cost_bound x) (by positivity)
    _ = 3*C * (span P^(3/100:ℝ) * (P:ℝ)^(16/25:ℝ)) := by ring
    _ ≤ (P:ℝ)^(1/250:ℝ) * (span P^(3/100:ℝ) * (P:ℝ)^(16/25:ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [span,limit, ← Real.rpow_mul y.le, ← Real.rpow_add y, ← Real.rpow_add y]
      norm_num

#print axioms cost_bound
#print axioms absorb
end LocalLegendre.RunHarvest
