import Conjectures.Goldbach.LocalLegendreRunShiftGridResult
import Conjectures.Goldbach.LocalLegendreRunShiftGridReserve
import Conjectures.Goldbach.LocalLegendreRunShiftGridMany

/-! Many distinct nonzero differences must have large positive real correlations if the critical zero count fails. -/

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


def cluster (N a u : ℝ) (T i : ℕ) :=
  ∃ l r : ℕ, 1 ≤ l ∧ 2^i ≤ l*smallX T ∧ r ≤ edge i ∧ 1 ≤ quota N a ∧
    quota N a < ((good l r (depth N a) u (target N a) (quota N a) (reserve N a)).card:ℝ)

theorem extract (n : RunTandem.Room N) (g : Regime N T i a)
    (o : obstruction N a u T i) : cluster N a u T i := by
  obtain ⟨l,r,x,t,v,h⟩ := o
  have j := quota_pos g
  have p := zero_lt_one.trans_le n.base
  have c : 0 ≤ bound N a := by unfold bound RunTandem.slack;positivity
  obtain ⟨s,m⟩ := loss n a
  exact ⟨l,r,x,t,v,j,many x (by unfold target;positivity) j c s m (reserve N a)
    (fun _ => by unfold reserve;positivity) (total_reserve n g) (counts n g x v) h⟩

theorem excess :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d u : ℝ} {S Z : Finset ℂ},
    Regime N T i a → d ∈ Set.Icc (16/100:ℝ) (41/100) →
    (∀ z ∈ Z, riemannZeta z=0 ∧ 1-d ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ z ∈ Z, peak T i z) →
    S ⊆ Z → (∀ z ∈ S, u ≤ z.im ∧ z.im ≤ u+span N) →
    N^(399/100*d+Locality.e) < (S.card:ℝ)*Z.card →
    ∃ v ∈ Set.Icc (T:ℝ) (2*T), cluster N a v T i := by
  filter_upwards [alternative, RunTandem.room] with N alt n T i a d u S Z g e y f sub w h
  obtain ⟨v,k,o⟩ := (alt g e y f sub w).resolve_left (not_le.mpr h)
  exact ⟨v,k,extract n g o⟩

#print axioms extract
#print axioms excess
end LocalLegendre.RunShiftGrid
