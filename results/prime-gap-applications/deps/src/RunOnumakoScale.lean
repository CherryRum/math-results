import RunToyakoResult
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


def start (n F : ℕ) := ⌊(log n)^2/F⌋₊
def depth (k : ℕ) := 5*k+5
def last (F d : ℕ) := 32*F^5*d
def width (F d : ℕ) := RunYakushidake.scale F (2*F^2)*d
def factor (F : ℕ) := 256*F^7

theorem exponent (k d : ℕ) : last (2^k) d=d*2^(depth k) := by
  rw [last,depth,pow_add,show 5*k=k*5 by omega,pow_mul]
  ring

theorem widthPos (p : 0< d) : 0< width F d := by
  unfold width RunYakushidake.scale
  positivity

theorem simple (p : 0<F) (d : ℕ) : width F d≤3*F^3*d ∧ width F d≤ last F d := by
  have h : width F d≤3*F^3*d := by
    unfold width RunYakushidake.scale
    apply Nat.mul_le_mul_right
    linarith only [Nat.one_le_pow 3 F p]
  exact ⟨h,h.trans (Nat.mul_le_mul_right d
    (by linarith only [Nat.pow_le_pow_right p (by decide : 3≤5),Nat.one_le_pow 3 F p]))⟩

theorem wide (p : 0<F) (t : (F:ℝ)*d≤(log n)^2) :
    (width F d:ℝ)^2≤ last F d*(log n)^2 := by
  have b := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _)
    (Nat.cast_le.mpr (simple p d).1) 2
  have g := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) (last F d))
  unfold last at *
  push_cast at b g ⊢
  linarith only [b,g,show 0≤(F:ℝ)^6*(d:ℝ)^2 by positivity]

theorem bounds (p : 0<F) (e : 2*(F:ℝ)^3≤(log n)^2) :
    F^2≤ start n F ∧ (F:ℝ)*start n F≤(log n)^2 ∧
    (log n)^2≤2*(F:ℝ)*start n F := by
  have z : 0<(F:ℝ) := by positivity
  have a := (Nat.floor_le (show 0≤(log n)^2/F by positivity))
  have b := Nat.lt_floor_add_one ((log n)^2/F)
  rw [le_div_iff₀ z] at a
  rw [div_lt_iff₀ z] at b
  have g : (1:ℝ)≤F^2 := by exact_mod_cast Nat.one_le_pow 2 F p
  have k : F^2≤ start n F := Nat.le_floor (by
    push_cast
    rw [le_div_iff₀ z]
    linarith only [e,show 0≤(F:ℝ)^3 by positivity])
  have h : (1:ℝ)≤ start n F := g.trans (by exact_mod_cast k)
  unfold start at *
  exact ⟨k,by linarith only [a],by linarith only [b,mul_le_mul_of_nonneg_left h z.le]⟩

#print axioms exponent
#print axioms widthPos
#print axioms simple
#print axioms wide
#print axioms bounds
end LocalLegendre.RunOnumako
