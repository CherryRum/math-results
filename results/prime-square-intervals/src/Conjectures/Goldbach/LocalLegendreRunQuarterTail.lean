import Conjectures.Goldbach.LocalLegendreRunQuarterBalance
import Conjectures.Goldbach.LocalLegendreRunCrossingTail

/-! Charge only the zeros that are actually detected by the integral, even if they are arbitrarily concentrated in the chosen band. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunQuarter
set_option maxHeartbeats 2500000

open Complex (I)

open LocalLegendre.RunCrossing (testIntegral threshold)

theorem integral_count {A K : ℝ} (a : 0 < A) (k : 0 < K) :
    ∃ B > (0:ℝ),∀ {T X : ℕ} {N σ : ℝ} (S : Finset ℂ), Scales N T → 1 ≤ T →
    σ ∈ Set.Icc (59/100:ℝ) 1 → (X:ℝ) ≤ (T:ℝ)^(1/10000:ℝ) →
    (∀ z ∈ S,σ ≤ z.re ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ v : ℝ,((S.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ K*(1+log T)) →
    (∀ z ∈ S,1/8 ≤ A*(1+log T)*((T:ℝ)^(51/100:ℝ))^(1/2-z.re)*testIntegral T X z) →
    (S.card:ℝ) ≤ B*(1+log T)^9*N^(1994/1000*(1-σ)) := by
  obtain ⟨C,c,h⟩ := RunNarrow.fourth
  refine ⟨C*K*(8*A)^4,by positivity,?_⟩
  intro T X N σ S sc ht s x g cell det
  have t : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have l : 0 < 1+log T := by linarith [log_nonneg t]
  have y := Real.one_le_rpow t (by norm_num : (0:ℝ) ≤ 51/100)
  apply scaled sc t s (Nat.cast_nonneg _) x a c k l
  apply h ht (by positivity) (by positivity)
  · exact fun z j => ⟨(zero_le_one.trans t).trans (g z j).2.1,(g z j).2.2⟩
  · intro j _
    apply le_trans _ (cell (j:ℝ))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z u
    obtain ⟨i,q⟩ := mem_filter.mp u
    have v := (Nat.floor_eq_iff ((zero_le_one.trans t).trans (g z i).2.1)).mp q
    exact mem_filter.mpr ⟨i,v.1,v.2.le⟩
  exact fun z j => threshold a l y (g z j).1 (det z j)

#print axioms integral_count
end LocalLegendre.RunQuarter
