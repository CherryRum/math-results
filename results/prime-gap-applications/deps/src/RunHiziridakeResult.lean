import RunHiziridakeSize
noncomputable section
namespace LocalLegendre.RunHiziridake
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

open RunWarusawa (variance dev)


def moment (N : ℕ) := ∀ (w : ℕ) (S : Finset ℕ) (A B : ℕ → ℕ),Family N w S A B →
    ∑i∈S,(dev (A i).sqrt (A i) (B i))^2≤128000001*(N:ℝ)^2*w

theorem splice (p : variance N) : moment N := by
  intro w S A B f
  have j := p _ _ _ _ _ (inner f)
  have y := crossing f (P:=S.filter (fun i => ¬B i<((A i).sqrt+1)^2))
    (filter_subset _ _) (fun _ k => le_of_not_gt (mem_filter.mp k).2)
  rw [←sum_filter_add_sum_filter_not S (fun i => B i<((A i).sqrt+1)^2)]
  exact (add_le_add j y).trans_eq (by ring)

theorem uniform (hr : RealWeil) : ∀ᶠ N : ℕ in atTop,moment N :=
  (RunWarusawa.uniform hr).mono (fun _ h => splice h)

#print axioms splice
#print axioms uniform
end LocalLegendre.RunHiziridake
