import RunKimuaneppuResult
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


structure Region (n F a b : ℕ) : Prop where
  lower : n^2≤ a
  left : a≤(n+1)^2
  order : a≤ b
  span : 2*((b:ℝ)-a)≤F*n*(log n)^2

structure Cover (n F d : ℕ) : Prop where
  setup : Setup n F d
  grid : Grid n F
  big : 4≤F
  room : 3*(F:ℝ)+F^2*(log n)^2≤ n

theorem large (hr : RealWeil) (p : 4≤F) :
    ∀ᶠ n : ℕ in atTop,Cover n F (RunOnumako.start n F) := by
  filter_upwards [RunOnumako.all hr (by omega : 0<F),RunFurenko.limit (by omega : 2≤F),
    RunMashu.negligible (2*(F:ℝ)^2) 2,eventually_ge_atTop (6*F)] with n g r s t
  exact ⟨g,r,p,by linarith only [s,show 6*(F:ℝ)≤ n by exact_mod_cast t]⟩

theorem shift (g : Cover n F d) (s : Region n F a b) :
    (↑(b+RunTakaozan.pad n F d:ℕ):ℝ)-a≤F*n*(log n)^2 := by
  have p : (4:ℝ)≤F := by exact_mod_cast g.big
  rw [Nat.cast_add]
  linarith only [(RunKimuaneppu.cost g.setup).2,s.span,
    mul_le_mul_of_nonneg_right p (by positivity : 0≤(n:ℝ)*(log n)^2)]

theorem inside (g : Cover n F d) (s : Region n F a b) :
    Bounds n F a (b+RunTakaozan.pad n F d) := by
  have t := shift g s
  have z : (a:ℝ)≤((n:ℝ)+1)^2 := by exact_mod_cast s.left
  have p : (1:ℝ)≤ n := by exact_mod_cast (RunOnumako.small g.setup).2.2.1
  have h := g.setup.p
  have y : (↑(b+RunTakaozan.pad n F d:ℕ):ℝ)-(n:ℝ)^2≤3*n+F*n*(log n)^2 := by
    linarith only [p,z,t]
  have e : (↑(b+RunTakaozan.pad n F d:ℕ):ℝ)≤(1+1/F)*(n:ℝ)^2 := by
    rw [add_mul,one_mul,←sub_le_iff_le_add',div_mul_eq_mul_div,one_mul,
      le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) F),
      mul_le_mul_of_nonneg_right g.room (Nat.cast_nonneg (α:=ℝ) n)]
  have v := (RunFurenko.arrange g.grid).2.2.1
  have x : (↑(b+RunTakaozan.pad n F d:ℕ):ℝ)≤2*(n:ℝ)^2 := by
    linarith only [e,mul_le_mul_of_nonneg_right v (sq_nonneg (n:ℝ))]
  exact ⟨s.lower,s.order.trans (Nat.le_add_right _ _),by exact_mod_cast x,e,t⟩

#print axioms large
#print axioms shift
#print axioms inside
end LocalLegendre.RunKoshimizu
