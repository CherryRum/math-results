import RunShikotsuHigh
import RunShikotsuLow
noncomputable section
namespace LocalLegendre.RunShikotsu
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

open RunHiziridake (Family moment rangeRow)

open RunHokendake (dyad diff)
open RunSaroma (discrepancy)
variable {F E h t : ℕ}

open RunMashu (full windows)

open RunAkan (apart)
variable {c z : ℕ}

open RunYakushidake (first second mass band Fits)
open RunSaroma (inner jump fluct raw meanLine)
open RunKuttara (Strip)
open RunKussharo (high low finalCost)
variable {G : ℕ → ℝ}


theorem lower (g : Prepared n (2^k) K D) (u : 0< d) (v : d≤D) :
    low n (2^k) d budget := by
  have y := geometric (firstRated g u v) (by positivity) (Subset.refl _)
  unfold low budget
  linarith only [y,show 0≤(n:ℝ)*d*(log n)^2 by positivity]

theorem combined (g : Prepared n (2^k) K D) (v : d≤D) (s : (2^k)^2≤ d)
    (q : n^2≤ z) (u : z≤2*n^2) :
    |RunAbashiri.mixed n (2^k) d z|≤ budget*RunAbashiri.unitCost n d := by
  have e : 0< d := (by positivity : 0<(2^k)^2).trans_le s
  have p : 0< n := (by have := g.pos;positivity : 0<8*2^k*D).trans_le g.room
  exact RunKussharo.oscillation p (lower g e v) (upper g v s q u)

#print axioms lower
#print axioms combined
end LocalLegendre.RunShikotsu
