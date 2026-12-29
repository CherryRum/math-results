import Conjectures.Goldbach.LocalLegendreRunShiftGridRates
import Conjectures.Goldbach.LocalLegendreRunShiftGridExcess

/-! A necessary family of violations of the three-term estimate, all at one height and for one interval. -/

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

open RunQuarter (Scales smallX limit)
open Locality (pay)
variable {N a d u H : ℝ} {T i : ℕ}

theorem critical :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d u : ℝ} {S Z : Finset ℂ},
    Regime N T i a → d ∈ Set.Icc (16/100:ℝ) (41/100) →
    (∀ z ∈ Z, riemannZeta z=0 ∧ 1-d ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ z ∈ Z, peak T i z) →
    S ⊆ Z → (∀ z ∈ S, u ≤ z.im ∧ z.im ≤ u+span N) →
    N^(399/100*d+Locality.e) < (S.card:ℝ)*Z.card →
    ∃ v ∈ Set.Icc (T:ℝ) (2*T), ∃ l r : ℕ, 1 ≤ l ∧ 2^i ≤ l*smallX T ∧ r ≤ edge i ∧
      1 ≤ quota N a ∧ ∃ J : Finset ℕ, quota N a < J.card ∧
        ∀ h ∈ J, quota N a ≤ h ∧ h < depth N a ∧ test N a v h < corr l r h v := by
  filter_upwards [excess, RunTandem.room] with N x n T i a d u S Z g e y f sub w h
  obtain ⟨v,k,l,r,p,m,t,z,b⟩ := x g e y f sub w h
  obtain ⟨lo,hi⟩ := height g k
  refine ⟨v,k,l,r,p,m,t,z,_,b,?_⟩
  intro j ij
  obtain ⟨jD,jp,u⟩ := mem_filter.mp ij
  have pos : 1 ≤ j := by exact_mod_cast z.trans jp
  refine ⟨jp,mem_range.mp jD,lt_of_le_of_lt ?_ u⟩
  unfold test
  rw [mul_add,add_comm]
  exact add_le_add (high_frequency n g hi) (low_frequency n g lo pos)

#print axioms critical
end LocalLegendre.RunShiftGrid
