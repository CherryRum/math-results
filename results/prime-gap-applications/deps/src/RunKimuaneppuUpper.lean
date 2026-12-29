import RunKimuaneppuJoin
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


theorem shrink (s : Bounds n F a b) (l : a≤J) (t : J≤K) (u : K≤ b) :
    Bounds n F J K := by
  have e : (a:ℝ)≤J := by exact_mod_cast l
  have h : (K:ℝ)≤ b := by exact_mod_cast u
  exact ⟨s.lower.trans l,t,u.trans s.upper,h.trans s.near,by linarith only [e,h,s.span]⟩

theorem upper (g : Setup n (2^k) d) (r : Grid n (2^k))
    (o : a≤ b) (s : Bounds n (2^k) a (b+RunTakaozan.pad n (2^k) d)) :
    sumPairs n (2^k) a b≤ n*((b:ℝ)-a)+fee k*baseCost n := by
  have j := RunOnumako.fits g (span (shrink s le_rfl o (Nat.le_add_right _ _)))
  have y := RunTakaozan.upper j
  change d*sumPairs n (2^k) a b≤ mass n (2^k) d a (b+RunTakaozan.pad n (2^k) d)+
    d*(d*((n:ℝ)*width (2^k) d*(log n)^2)) at y
  have t := (abs_le.mp (combine g r s)).2
  rw [Nat.cast_add] at t
  obtain ⟨x,v⟩ := cost g
  have p := j.shift
  unfold baseCost at t ⊢
  apply le_of_mul_le_mul_left _ (by positivity : 0<(d:ℝ))
  linarith only [t,y,mul_le_mul_of_nonneg_left v (by positivity : 0≤(d:ℝ)*n),
    mul_le_mul_of_nonneg_left x (by positivity : 0≤(d:ℝ)*n*(log n)^2)]

theorem feeFloor (k : ℕ) : 2≤ fee k := by
  unfold fee RunToyako.price RunShikotsu.budget
  linarith only [Nat.cast_nonneg (α:=ℝ) (RunOnumako.depth k)]

theorem margin (s : Bounds n F a b) (p : 0<F) :
    (1/(F:ℝ))*(n*((b:ℝ)-a))≤ baseCost n := by
  have u := mul_le_mul_of_nonneg_left s.span (by positivity : 0≤(1/(F:ℝ))*n)
  exact le_trans (le_of_eq (by ring)) (u.trans_eq (by unfold baseCost;field_simp))

#print axioms shrink
#print axioms upper
#print axioms feeFloor
#print axioms margin
end LocalLegendre.RunKimuaneppu
