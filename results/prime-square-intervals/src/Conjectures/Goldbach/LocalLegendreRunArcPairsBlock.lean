import Conjectures.Goldbach.LocalLegendreRunArcPairsCells

/-! Apply the sampling bound to any translated-window partition of the nonnegative ordinates under the analytic cutoff. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunArcPairs
open RunTriplePairs (Size divisors)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}
open LocalLegendre.RunTandem (slack Boxes loadSq)

theorem actual_boxes (t : 0 ≤ K)
    (x : ∀ z ∈ Z, z.re ∈ Set.Icc σ (σ+1)) (p : ∀ z ∈ Z, 0 ≤ z.im)
    (q : ∀ v : ℝ, ((Z.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ K) :
    Boxes (cell N Z) (count N) (step N) σ K := by
  refine ⟨t,fun _ _ _ i => x _ (mem_filter.mp i).1,?_,?_⟩
  · intro j _ z i
    obtain ⟨a,b⟩ := mem_filter.mp i
    have e := in_cell N z
    rwa [abs_of_nonneg (p _ a),b] at e
  intro j _ v
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (show cell N Z j ⊆ Z from
    filter_subset ..)))).trans (q v)

theorem critical (s : Size N ((2*M)^k)) (r : σ ∈ Set.Icc (1/2:ℝ) (76/100))
    (m : 1 ≤ M) (l : k ≤ 3) (a : ∀ n, ‖A n‖ ≤ n.divisors.card)
    (b : ∀ n, n < M → A n = 0) (x : ∀ z ∈ Z, z.re ∈ Set.Icc σ (σ+1))
    (p : ∀ z ∈ Z, 0 ≤ z.im)
    (q : ∀ v : ℝ, ((Z.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ slack N)
    (big : ∀ z ∈ Z, 1/slack N ≤ ‖dirichletPoly A (2*M) z‖) :
    loadSq (cell N Z) (count N) ≤ N^(399/100*(1-σ)) := by
  have d := room_step s.toRoom
  have w := actual_boxes (N:=N) (by linarith only [s.big] : 0 ≤ slack N) x p q
  exact detector s w r le_rfl (Nat.succ_pos _) d.1 d.2 m l a b
    (fun _ _ z i => big z (mem_filter.mp i).1)

#print axioms actual_boxes
#print axioms critical
end LocalLegendre.RunArcPairs
