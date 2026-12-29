import RunShiomidakeFrame
import RunSenjogatakeResult
noncomputable section
namespace LocalLegendre.RunShiomidake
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


theorem estimate (c : RunSenjogatake.control N) (f : Panel N w S R A B) :
    ∑i∈S,(weighted (R i) (A i) (B i))^2≤42393600*w*(log N)^2 := by
  have y {j} (h : j≤ depthAt w) := size f.start f.pos f.small h
  have t (j : ℕ) (_ : j< depthAt w) : rad N (spanAt w j)=2*rad N (spanAt w (j+1)) := by
    rw [rad,rad,middle w j,mul_div_assoc]
  have d (j : ℕ) (_ : j< depthAt w) :
      70656*spanAt w j*(log N)^2=2*(70656*spanAt w (j+1)*(log N)^2) := by
    rw [middle w j];ring
  have p := RunKitadake.many (J:=S) (k:=depthAt w)
    (F:=fun i => tube (scale N (spanAt w i))) (H:=fun i => rad N (spanAt w i))
    (R:=fun i => (R i:ℝ)) (U:=fun i => cut (A i)) (V:=fun i => cut (B i))
    (Y:=fun i => 70656*spanAt w i*(log N)^2) (fun _ j => RunAinodake.shape (y j)) t d
    (fun _ j => (edges f j).1) (fun _ j => (edges f j).2.1) (fun _ j => (edges f j).2.2)
    (fun _ j => c _ S A R (y j) f.first (fun _ l => ⟨f.rows _ l,(endpoints f l).1⟩))
    (fun _ j => c _ S B R (y j) f.second (fun _ l => ⟨f.rows _ l,(endpoints f l).2⟩))
  have h : 0<N := by have := f.start;omega
  rw [start] at p
  apply le_trans _ (p.trans (le_of_eq (by ring)))
  exact le_of_eq (sum_congr rfl fun i j => congrArg (·^2)
    (identify (h.trans_le (mem_Ico.mp (f.rows _ j)).1) (mem_Ico.mp (f.rows _ j)).2
      (f.segments _ j)).symm)

theorem uniform (hr : RealWeil) : ∀ᶠ N : ℕ in atTop,
    ∀ (w : ℕ) (S : Finset ℕ) (R A B : ℕ → ℕ),Panel N w S R A B →
    ∑i∈S,(weighted (R i) (A i) (B i))^2≤42393600*w*(log N)^2 := by
  filter_upwards [RunSenjogatake.cost hr] with N c w S R A B f
  exact estimate c f

#print axioms estimate
#print axioms uniform
end LocalLegendre.RunShiomidake
