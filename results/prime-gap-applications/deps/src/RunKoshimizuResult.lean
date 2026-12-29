import RunKoshimizuBounds
noncomputable section
namespace LocalLegendre.RunKoshimizu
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

open RunShikotsu (part Prepared budget rating rightBand geometric)
open RunAbashiri (Frame)

open RunToyako (price)

open RunOnumako (Setup width)
open RunTakaozan (sumPairs)
open RunTakkobu (Bounds)
open RunFurenko (Grid)

open RunKimuaneppu (fee baseCost)


theorem exactBounds (g : Cover n (2^k) d) (s : Region n (2^k) a b) :
    n*((b:ℝ)-a)-fee k*baseCost n≤ sumPairs n (2*2^k) a b ∧
    sumPairs n (2^k) a b≤ n*((b:ℝ)-a)+fee k*baseCost n ∧
    (b:ℝ)≤(1+1/(↑(2^k:ℕ):ℝ))*(n:ℝ)^2 := by
  have v := inside g s
  obtain ⟨x,y⟩ := RunKimuaneppu.both g.setup g.grid s.order v
  exact ⟨x,y,(Nat.cast_le.mpr (Nat.le_add_right _ _)).trans v.near⟩

theorem uniform (hr : RealWeil) (h : 4≤2^k) :
    ∀ᶠ n : ℕ in atTop,∀a b : ℕ,Region n (2^k) a b →
      n*((b:ℝ)-a)-fee k*baseCost n≤ sumPairs n (2*2^k) a b ∧
      sumPairs n (2^k) a b≤ n*((b:ℝ)-a)+fee k*baseCost n ∧
      (b:ℝ)≤(1+1/(↑(2^k:ℕ):ℝ))*(n:ℝ)^2 := by
  filter_upwards [large hr h] with n g a b s
  exact exactBounds g s

#print axioms exactBounds
#print axioms uniform
end LocalLegendre.RunKoshimizu
