import RunUtoroLength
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


theorem upper (g : Region n F a b) (e : amount a b≤ total (central n F a b)+30003)
    (x : sumPairs n F a b≤ n*((b:ℝ)-a)+C*baseCost n) :
    baseCost n*amount a b-n*((b:ℝ)-a)≤(C+30003)*baseCost n := by
  have t := (RunNantaisan.bounds g.lower b F).1
  have u := mul_le_mul_of_nonneg_left e (by unfold baseCost;positivity : 0≤ baseCost n)
  unfold baseCost at *
  linarith only [t,u,x]

theorem lower (f : 0<F) (g : Region n F a b) (p : 0≤C)
    (x : n*((b:ℝ)-a)-C*baseCost n≤ sumPairs n (2*F) a b)
    (y : (b:ℝ)≤(1+1/F)*(n:ℝ)^2) :
    n*((b:ℝ)-a)-baseCost n*amount a b≤(C+1)*baseCost n := by
  have h : 0≤ amount a b := by
    unfold amount RunNantaisan.total
    exact sum_nonneg fun _ _ => by unfold RunNantaisan.unit;positivity
  have t := (RunNantaisan.base g.lower b (2*F)).trans (mul_le_mul_of_nonneg_right y
    (by positivity : 0≤ amount a b*(log n)^2))
  have u : 0≤ baseCost n := by unfold baseCost;positivity
  by_cases z : n*((b:ℝ)-a)≤ baseCost n*amount a b
  · exact le_trans (sub_nonpos.mpr z) (by positivity)
  have v : 1/(F:ℝ)*(n*((b:ℝ)-a))≤ baseCost n := by
    have d : (b:ℝ)-a≤F*n*(log n)^2 := by
      linarith only [g.span,show 0≤(b:ℝ)-a from sub_nonneg.mpr (by exact_mod_cast g.order)]
    have w := mul_le_mul_of_nonneg_left d (by positivity : 0≤1/(F:ℝ)*n)
    exact le_trans (le_of_eq (by ring)) (w.trans_eq (by unfold baseCost;field_simp))
  have l := (mul_le_mul_of_nonneg_left (le_of_not_ge z) (by positivity : 0≤1/(F:ℝ))).trans v
  unfold baseCost at *
  linarith only [x,t,l]

#print axioms upper
#print axioms lower
end LocalLegendre.RunUtoro
