import RunNoriCramer
import WeilUnderRH
import Main

/-! Apply the local RH proof. The last result is the fourth-logarithm upper-bound
variant of Erdős 233. The second-logarithm conjecture remains open. -/
noncomputable section
namespace LocalLegendre.RunNori
open Finset Filter MeasureTheory PrimeGaps
open scoped Topology Classical ContDiff ComplexConjugate Real ArithmeticFunction
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {m : ℝ → ℂ} {T D E c h : ℝ} {S : Finset ℕ} {b x : ℕ → ℝ}
open PrimeGaps.PositiveSide
variable {k : ℝ → ℂ}
open Wings Real
variable {r n H M N : ℕ} {δ ε : ℝ}
variable {B : ℝ}
variable {G : ℝ} {s : ℕ}
open RunClove RunThyme
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}
variable (F : ℕ → ContDiffBump (0:ℝ))
variable {L w : ℕ → ℝ}
variable {len : ℕ → ℕ}
variable {C : ℝ}
open RunTulsi
variable {P Q X i j : ℕ} {q : ℕ → ℕ} {A R Y : ℝ}
variable {α ξ : ℝ} {J : ℕ}
variable {η Z : ℝ}
variable {Y₀ : ℕ} {t : ℝ}
variable {a : ℝ}

theorem applied_stage (g : 0 < G) (h : 0 ≤ η) (k : (1-η^3)/6 < R) :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (q : ℕ → ℕ), shell X G q S → emptyInside S q →
      ∀ J : ℕ, 0 < J → J ≤ X → η*log X ≤ log (tick X J) → covered S q X J 1 →
        ∑ i ∈ S, massGap i (q i) < R*(log X)^3 :=
  stage (realWeil_of_RH _root_.riemannHypothesis) g h k

theorem applied_normalized (g : 0 < G) (r : 7/48 < R) :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (q : ℕ → ℕ), shell X G q S → emptyInside S q →
      ∑ i ∈ S, massGap i (q i) < R*(log X)^3 :=
  normalized (realWeil_of_RH _root_.riemannHypothesis) g r

theorem applied_global (r : 7/12 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (q : ℕ → ℕ), intervals X q S →
      ∑ i ∈ S, sqLen i (q i) < B*X*(log X)^3 :=
  global_bound (realWeil_of_RH _root_.riemannHypothesis) r

theorem applied_prime_bound (r : 7/12 < B) :
    ∀ᶠ N : ℕ in atTop, (squares N:ℝ) < B*nthP N*(log (nthP N))^3 :=
  prime_bound (realWeil_of_RH _root_.riemannHypothesis) r

theorem applied_indexed (r : 7/12 < B) :
    ∀ᶠ N : ℕ in atTop, (squares N:ℝ) < B*N*(log N)^4 :=
  indexed (realWeil_of_RH _root_.riemannHypothesis) r

theorem applied_explicit :
    ∀ᶠ N : ℕ in atTop, (squares N:ℝ) < 0.583334*N*(log N)^4 :=
  applied_indexed (by norm_num)

open Asymptotics in
theorem applied_cramer :
    (fun N : ℕ => ((∑ i ∈ range N, gap i ^ 2) : ℝ)) =O[atTop]
      (fun N : ℕ => (N:ℝ) * (log N)^4) :=
  cramer (realWeil_of_RH _root_.riemannHypothesis)

#print axioms applied_stage
#print axioms applied_normalized
#print axioms applied_global
#print axioms applied_prime_bound
#print axioms applied_indexed
#print axioms applied_explicit
#print axioms applied_cramer
end LocalLegendre.RunNori
