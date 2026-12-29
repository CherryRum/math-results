import RunWarusawaBudget
import RunShiomidakeResult
noncomputable section
namespace LocalLegendre.RunWarusawa
open Finset Filter Real MeasureTheory
open PrimeGaps (RealWeil)
open scoped ContDiff ComplexConjugate Real ArithmeticFunction
open RunNami
open PrimeGaps.Wings (wt wt_nonneg)
open RunClove RunThyme
open RunTulsi (kernel)
variable {J K U V s : ℕ} {Y α u v : ℝ} {S : Finset ℕ} {x : ℕ → ℝ}
open scoped Classical Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {N n m p q r M D d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C δ κ ρ θ : ℝ}


variable {R A B : ℕ → ℕ}
open RunKitadake (Around)

open RunAinodake (Size fit bounds Place Spaced rad scale step)
open RunTulsi (shrink swap)

variable {w : ℕ}

open RunShiomidake (Panel)

open RunArakawadake (rest residual)


def variance (N : ℕ) := ∀ (w : ℕ) (S : Finset ℕ) (R A B : ℕ → ℕ),Panel N w S R A B →
    ∑i∈S,(dev (R i) (A i) (B i))^2≤128000000*(N:ℝ)^2*w

theorem uniform (hr : RealWeil) : ∀ᶠ N : ℕ in atTop,variance N := by
  filter_upwards [RunShiomidake.uniform hr,RunArakawadake.total] with N p q w S R A B f
  exact combine f (p _ _ _ _ _ f) (q _ _ _ _ _ f)

#print axioms uniform
end LocalLegendre.RunWarusawa
