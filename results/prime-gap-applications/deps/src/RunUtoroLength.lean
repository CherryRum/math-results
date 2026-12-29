import RunKoshimizuResult
import RunHiuchigatakeResult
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


theorem assign (p : 0< n) (f : 0<F) (g : Region n F a b)
    (u : 2*n*(log n)^2≤(b:ℝ)-a)
    (j : 4*(F:ℝ)≤(log n)^2) (k : (F:ℝ)^3*(log n)^6≤ n) :
    ∃w : ℕ,Range n w a b ∧ 4≤ w ∧ 4*F≤ w ∧ (log n)^2≤ w ∧ (w:ℝ)≤F*(log n)^2 := by
  let w := (b-a)/n
  have v := g.order
  have l : a+w*n≤ b := by have t : w*n≤ b-a := Nat.div_mul_le_self _ _;omega
  have r : b< a+(w+1)*n := by
    have t : b-a<(w+1)*n := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self w)
    omega
  have y : (a:ℝ)+w*(n:ℝ)≤ b := by exact_mod_cast l
  have z : (b:ℝ)< a+(w+1:ℝ)*n := by exact_mod_cast r
  have b₁ : 1≤(log n)^2 := by
    linarith only [j,show (1:ℝ)≤F by exact_mod_cast f]
  have t : (log n)^2≤ w := by
    apply le_of_mul_le_mul_left _ (by positivity : 0<(n:ℝ))
    linarith only [u,z,mul_le_mul_of_nonneg_left b₁ (Nat.cast_nonneg (α:=ℝ) n)]
  have h : 4*F≤ w := by exact_mod_cast (show 4*(F:ℝ)≤ w from j.trans t)
  have e : (w:ℝ)≤F*(log n)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0<(n:ℝ))
    linarith only [y,g.span,show 0≤(n:ℝ)*w by positivity]
  have s : (w:ℝ)^3≤ n := by
    linarith only [k,pow_le_pow_left₀ (Nat.cast_nonneg _) e 3]
  exact ⟨w,⟨g.lower,g.left,l,r,by exact_mod_cast s⟩,by omega,h,t,e⟩

theorem tail (f : 0<F) : ∀ᶠ n : ℕ in atTop,∀a b : ℕ,Region n F a b →
    2*n*(log n)^2≤(b:ℝ)-a →
    amount a b≤ total (central n F a b)+30003 := by
  have v := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [RunHiuchigatake.all f,RunMashu.negligible ((F:ℝ)^3) 6,
    ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp v).eventually_ge_atTop (4*(F:ℝ)),
    eventually_ge_atTop 2] with n t k h p a b g u
  obtain ⟨w,r,y,l,s,e⟩ := assign (by omega) f g u h k
  have z : 0< log n := log_pos (by exact_mod_cast p)
  apply le_of_mul_le_mul_left _ (by positivity : 0<(F:ℝ)*(log n)^2)
  linarith only [t _ _ _ r y l s,e]

#print axioms assign
#print axioms tail
end LocalLegendre.RunUtoro
