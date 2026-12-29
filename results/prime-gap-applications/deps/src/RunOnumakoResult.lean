import RunOnumakoSelect
noncomputable section
namespace LocalLegendre.RunOnumako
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


structure Span (n F a b : ℕ) : Prop where
  lower : n^2≤ a
  order : a≤ b
  upper : b≤2*n^2
  length : (b:ℝ)-a≤F*n*(log n)^2

theorem small (g : Setup n F d) : 0< d ∧ 2*F^2*d≤ n ∧ 0< n ∧ 2*F*d≤ n := by
  have p := g.p
  have y := (Nat.one_le_pow 2 F p).trans g.lower
  have t := g.prepared.room
  unfold last at t
  have k : 2*F^2*d≤ n := by
    linarith only [t,Nat.mul_le_mul_right d (Nat.pow_le_pow_right p (by decide : 2≤6)),
      Nat.zero_le (F^6*d)]
  exact ⟨y,k,(by positivity : 0<2*F^2*d).trans_le k,
    by linarith only [k,Nat.mul_le_mul_right d (Nat.pow_le_pow_right p (by decide : 1≤2))]⟩

theorem fits (g : Setup n F d) (s : Span n F a b) :
    Fits n F (2*F^2) d a b := by
  obtain ⟨x,_,y,v⟩ := small g
  refine ⟨y,g.p,x,v,s.lower,s.order,s.upper,?_⟩
  have t : (b:ℝ)-a≤2*F^2*n*d := by
    linarith only [s.length,mul_le_mul_of_nonneg_left g.span
      (by positivity : 0≤(F:ℝ)*n)]
  rw [←Nat.cast_sub s.order] at t
  exact_mod_cast t

theorem bound (g : Setup n (2^k) d) (s : Span n (2^k) a b) :
    |mass n (2^k) d a b-(d:ℝ)*meanLine n (2^k) a b|≤
      price (depth k)*RunAbashiri.unitCost n d := by
  have j := fits g s
  have l := g.prepared
  have v := (simple g.p d).2
  have z := wide g.p g.size
  have t := g.finalRoom
  rw [exponent] at l v z t
  exact RunToyako.logarithmic l g.lower s.lower s.upper
    (RunAbashiri.frame g.tall j) (widthPos j.shift) v z t

theorem uniform (hr : RealWeil) (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀a b : ℕ,Span n (2^k) a b →
      |mass n (2^k) (start n (2^k)) a b-(start n (2^k):ℝ)*meanLine n (2^k) a b|≤
        price (depth k)*RunAbashiri.unitCost n (start n (2^k)) := by
  filter_upwards [all hr (by positivity : 0<2^k)] with n g a b s
  exact bound g s

#print axioms small
#print axioms fits
#print axioms bound
#print axioms uniform
end LocalLegendre.RunOnumako
