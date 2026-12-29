import RunOnumakoResult
import RunTakkobuResult
import RunTakaozanResult
noncomputable section
namespace LocalLegendre.RunKimuaneppu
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


def baseCost (n : ℕ) := (n:ℝ)^2*(log n)^2
def fee (k : ℕ) := price (RunOnumako.depth k)+11

theorem span (s : Bounds n F a b) : RunOnumako.Span n F a b :=
  ⟨s.lower,s.order,s.upper,s.span⟩

theorem combine (g : Setup n (2^k) d) (r : Grid n (2^k)) (s : Bounds n (2^k) a b) :
    |mass n (2^k) d a b-d*(n*((b:ℝ)-a))|≤
      d*((fee k-3)*baseCost n) := by
  have m := RunOnumako.bound g (span s)
  have y := RunTakkobu.bounded r s
  obtain ⟨p,q⟩ := abs_le.mp m
  obtain ⟨z,t⟩ := abs_le.mp y
  unfold RunAbashiri.unitCost at p q
  rw [abs_le,fee,baseCost]
  constructor <;> linarith only [p,q,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) d)]

theorem cost (g : Setup n F d) :
    (d:ℝ)*width F d≤ n ∧ (RunTakaozan.pad n F d:ℝ)≤2*n*(log n)^2 := by
  have v := g.finalRoom
  have p := g.p
  have y : d≤RunOnumako.last F d := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨le_trans ?_ v,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr y) (by positivity))
    exact le_mul_of_one_le_right (by positivity) g.tall
  unfold RunTakaozan.pad
  push_cast
  linarith only [mul_le_mul_of_nonneg_right g.size (Nat.cast_nonneg (α:=ℝ) n)]

#print axioms span
#print axioms combine
#print axioms cost
end LocalLegendre.RunKimuaneppu
