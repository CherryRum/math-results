import Conjectures.Goldbach.LocalLegendreRunTandemZeros
import AnalyticNumberTheory.PrimeDistribution.InghamTypeI

/-! The actual Ingham dyadic coefficients obey both hypotheses of the large-value theorem. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunTandem
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}

theorem block_coeff (h : ∀ n, ‖A n‖ ≤ n.divisors.card) (X U i : ℕ) :
    (∀ n,‖Ingham.blockCoeff A X U i n‖ ≤ n.divisors.card) ∧
    (∀ n, n < 2^i → Ingham.blockCoeff A X U i n = 0) := by
  constructor
  · intro n
    unfold Ingham.blockCoeff
    split
    · exact h n
    rw [norm_zero]
    positivity
  intro n j
  unfold Ingham.blockCoeff
  split
  · rename_i e
    have w := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    rw [e.2.2] at w
    omega
  rfl

theorem dyadic :
    ∀ᶠ N : ℝ in atTop, ∀ {T i X U : ℕ} {σ : ℝ} {Z : Finset ℂ} {A : ℕ → ℂ},
      1 ≤ T → (T:ℝ) ≤ height N → selected N (2^i) →
      σ ∈ Set.Icc (1/2:ℝ) (84/100) → (∀ n, ‖A n‖ ≤ n.divisors.card) →
      (∀ z ∈ Z,riemannZeta z=0 ∧ σ ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧
        z.im ≤ 2*T ∧ z.im ≤ height N) →
      (∀ z ∈ Z,1/(64*(1+log T)) ≤
        ‖dirichletPoly (Ingham.blockCoeff A X U i) (2*2^i) z‖) →
      loadSq (cell N Z) (count N) ≤ N^(38/10*(1-σ)) ∧
      ((nearPairs N Z).card:ℝ) ≤ 32*N^(38/10*(1-σ)) := by
  filter_upwards [zeros] with N g T i X U σ Z A t h l s a j hit
  obtain ⟨c,p⟩ := block_coeff a X U i
  exact g t h (Nat.one_le_pow i 2 (by decide)) l s c p j hit

#print axioms block_coeff
#print axioms dyadic
end LocalLegendre.RunTandem
