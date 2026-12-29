import RunKimuaneppuUpper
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


theorem lower (g : Setup n (2^k) d) (r : Grid n (2^k))
    (o : a≤ b) (s : Bounds n (2^k) a (b+RunTakaozan.pad n (2^k) d)) :
    n*((b:ℝ)-a)-fee k*baseCost n≤ sumPairs n (2*2^k) a b := by
  have f := g.p
  have w := shrink s le_rfl o (Nat.le_add_right _ _)
  have h : 0≤ baseCost n := by unfold baseCost;positivity
  have y := (cost g).2
  have m : (n:ℝ)*RunTakaozan.pad n (2^k) d≤2*baseCost n := by
    unfold baseCost
    linarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) n)]
  by_cases j : a+RunTakaozan.pad n (2^k) d≤ b
  · obtain ⟨p,l,_,v⟩ := RunOnumako.small g
    have e : 2*(↑(2^k:ℕ):ℝ)*d≤1/(↑(2^k:ℕ):ℝ)*n := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
      have t : 2*(↑(2^k:ℕ):ℝ)^2*d≤ n := by exact_mod_cast l
      linarith only [t]
    have b₁ := RunTakaozan.lower f v w.upper (by positivity) e a
    have b₂ := (abs_le.mp (combine g r (shrink w (Nat.le_add_right _ _) j le_rfl))).1
    rw [Nat.cast_add] at b₂
    have b₃ := margin w f
    by_cases z : (n:ℝ)*((b:ℝ)-a)≤ sumPairs n (2*2^k) a b
    · linarith only [z,mul_le_mul_of_nonneg_right (feeFloor k) h,h]
    have t := mul_le_mul_of_nonneg_left (le_of_not_ge z)
      (by positivity : 0≤1/(↑(2^k:ℕ):ℝ))
    apply le_of_mul_le_mul_left _ (by positivity : 0<(d:ℝ))
    linarith only [b₁,b₂,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_left (t.trans b₃) (Nat.cast_nonneg (α:=ℝ) d)]
  have e : (b:ℝ)≤ a+(RunTakaozan.pad n (2^k) d:ℝ) := by exact_mod_cast (le_of_not_ge j)
  have v : 0≤ sumPairs n (2*2^k) a b := sum_nonneg fun _ _ => RunTakaozan.crossNonneg _ _ _ _
  linarith only [v,m,mul_le_mul_of_nonneg_right (feeFloor k) h,
    mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) n)]

theorem both (g : Setup n (2^k) d) (r : Grid n (2^k))
    (o : a≤ b) (s : Bounds n (2^k) a (b+RunTakaozan.pad n (2^k) d)) :
    n*((b:ℝ)-a)-fee k*baseCost n≤ sumPairs n (2*2^k) a b ∧
    sumPairs n (2^k) a b≤ n*((b:ℝ)-a)+fee k*baseCost n :=
  ⟨lower g r o s,upper g r o s⟩

#print axioms lower
#print axioms both
end LocalLegendre.RunKimuaneppu
