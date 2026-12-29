import RunOnumakoScale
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


structure Setup (n F d : ℕ) : Prop where
  p : 0<F
  tall : 1≤ log n
  lower : F^2≤ d
  size : (F:ℝ)*d≤(log n)^2
  span : (log n)^2≤2*(F:ℝ)*d
  prepared : Prepared n F (factor F) (last F d)
  finalRoom : (last F d:ℝ)*width F d*log n≤ n

theorem select (p : 0<F) (h : full n (32*F) (factor F))
    (a : 1≤ log n) (e : 2*(F:ℝ)^3≤(log n)^2)
    (s : 256*(F:ℝ)^6*(log n)^2≤ n) (u : 96*(F:ℝ)^8*(log n)^5≤ n) :
    Setup n F (start n F) := by
  obtain ⟨y,z,r⟩ := bounds p e
  have v : 0< start n F := (Nat.one_le_pow 2 F p).trans y
  have b : (start n F:ℝ)≤(log n)^2 :=
    le_trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast p)) z
  have w : 8*F*last F (start n F)≤ n := by
    have l := mul_le_mul_of_nonneg_left b (by positivity : 0≤256*(F:ℝ)^6)
    have j : (8:ℝ)*F*last F (start n F)≤ n := by
      unfold last;push_cast;linarith only [s,l]
    exact_mod_cast j
  have t : (↑(8*F^2*last F (start n F):ℕ):ℝ)≤ factor F*(log n)^2 := by
    unfold last factor
    push_cast
    linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0≤(F:ℝ)^7)]
  refine ⟨p,a,y,z,r,⟨h,w,t,by unfold last;positivity,p⟩,?_⟩
  have k : (width F (start n F):ℝ)≤3*F^3*start n F := by exact_mod_cast (simple p _).1
  have q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k
    (Nat.cast_nonneg (α:=ℝ) (last F (start n F)))) (log_natCast_nonneg n)
  unfold last at q ⊢
  push_cast at q ⊢
  linarith only [q,u,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) b 2)
    (by positivity : 0≤(F:ℝ)^8*log n)]

theorem all (hr : RealWeil) (p : 0<F) :
    ∀ᶠ n : ℕ in atTop,Setup n F (start n F) := by
  have v := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [RunMashu.uniform hr (by positivity : 0<32*F) (factor F),v.eventually_ge_atTop 1,
    ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp v).eventually_ge_atTop
      (2*(F:ℝ)^3),RunMashu.negligible (256*(F:ℝ)^6) 2,
    RunMashu.negligible (96*(F:ℝ)^8) 5] with n h a e s u
  exact select p h a e s u

#print axioms select
#print axioms all
end LocalLegendre.RunOnumako
