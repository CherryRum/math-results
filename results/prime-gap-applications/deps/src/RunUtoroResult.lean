import RunUtoroBounds
noncomputable section
namespace LocalLegendre.RunUtoro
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

open RunKoshimizu (Region)
open RunNantaisan (amount central total)
open RunNishiazuma (Range)


def allowance (k : ℕ) := fee k+30003

theorem whole (hr : RealWeil) (f : 4≤2^k) : ∀ᶠ n : ℕ in atTop,
    ∀a b : ℕ,Region n (2^k) a b → 2*n*(log n)^2≤(b:ℝ)-a →
    |baseCost n*amount a b-n*((b:ℝ)-a)|≤ allowance k*baseCost n := by
  filter_upwards [tail (by positivity : 0<2^k),RunKoshimizu.uniform hr f] with n t v a b g u
  obtain ⟨x,y,z⟩ := v _ _ g
  have p : 0≤ fee k := by linarith only [RunKimuaneppu.feeFloor k]
  have l := lower (by positivity) g p x z
  have r := upper g (t a b g u) y
  rw [abs_le,allowance]
  exact ⟨by linarith only [l,show 0≤ baseCost n by unfold baseCost;positivity],r⟩

theorem uniform (hr : RealWeil) (f : 4≤2^k) : ∀ᶠ n : ℕ in atTop,
    ∀a b : ℕ,Region n (2^k) a b → 2*n*(log n)^2≤(b:ℝ)-a →
    |amount a b-((b:ℝ)-a)/(n*(log n)^2)|≤ allowance k := by
  filter_upwards [whole hr f,eventually_ge_atTop 2] with n t p a b g u
  have y : 0< log n := log_pos (by exact_mod_cast p)
  have z : 0<(n:ℝ) := by exact_mod_cast (show 0< n by omega)
  have l : 0< baseCost n := by unfold baseCost;positivity
  apply le_of_mul_le_mul_right _ l
  rw [←abs_of_pos l,←abs_mul,abs_of_pos l]
  apply le_trans _ (t a b g u)
  exact le_of_eq (congrArg abs (by unfold baseCost;field_simp))

#print axioms whole
#print axioms uniform
end LocalLegendre.RunUtoro
