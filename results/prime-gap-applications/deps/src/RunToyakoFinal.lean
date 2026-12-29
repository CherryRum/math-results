import RunToyakoBand
noncomputable section
namespace LocalLegendre.RunToyako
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


theorem rated (g : Prepared n F K D) (q : n^2≤ a) (u : b≤2*n^2)
    (f : Frame n F M a b) (m : 0<M) (v : M≤D) :
    rating n F (band n F) (fun i => (deviation n a b i)^2)
      (8060000000*(n:ℝ)^3*D*(log n)^2) := by
  intro c l r P s y
  have h (i) (e : i∈P) : (c:ℝ)^2*(deviation n a b i)^2≤
      (n:ℝ)^2*(discrepancy n (a/i) (b/i))^2 := by
    rw [deviation,←mul_pow,←mul_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (y i e).2) 2) (sq_nonneg _)
  have t := sum_le_sum h
  rw [←mul_sum,←mul_sum] at t
  apply le_of_mul_le_mul_left _ (by positivity : 0<(c:ℝ))
  linarith only [t,mul_le_mul_of_nonneg_left (block g q u f m v l r s y) (sq_nonneg (n:ℝ))]

theorem point (f : Frame n F M a b) (j : i∈band n F) :
    (raw n a b i)^2≤2*(deviation n a b i)^2+2*(n:ℝ)^2*M^2 := by
  have h : (a/i:ℕ)≤ b/i := Nat.div_le_div_right f.order
  have t : (↑(b/i:ℕ):ℝ)-(a/i:ℕ)≤M := by
    linarith only [show (↑(b/i:ℕ):ℝ)≤(a/i:ℕ)+(M:ℝ) by exact_mod_cast f.narrow i j]
  have z : 0≤(↑(b/i:ℕ):ℝ)-(a/i:ℕ) := sub_nonneg.mpr (by exact_mod_cast h)
  have v : 0≤ raw n a b i-deviation n a b i ∧
      raw n a b i-deviation n a b i≤(n:ℝ)*M := by
    rw [raw,deviation,discrepancy,RunYakushidake.second,←mul_sub,sub_sub_cancel]
    exact ⟨mul_nonneg (by positivity) z,mul_le_mul (Nat.cast_le.mpr (mem_Ioc.mp j).2)
      t z (by positivity)⟩
  linarith only [pow_le_pow_left₀ v.1 v.2 2,sq_nonneg (raw n a b i-2*deviation n a b i)]

theorem terminal (g : Prepared n (2^k) K D) (q : n^2≤ a) (u : b≤2*n^2)
    (f : Frame n (2^k) M a b) (m : 0<M) (v : M≤D)
    (s : (M:ℝ)^2≤D*(log n)^2) : finalCost n (2^k) D a b budget := by
  have t := geometric (rated g q u f m v) (by positivity) (Subset.refl _)
  have h := sum_le_sum (fun _ j => point f j)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h
  have r : ((band n (2^k)).card:ℝ)≤ n := by rw [RunYakushidake.band,Nat.card_Ioc];exact_mod_cast Nat.sub_le _ _
  unfold finalCost budget
  linarith only [t,h,mul_le_mul_of_nonneg_right r (by positivity : 0≤(n:ℝ)^2*M^2),
    mul_le_mul_of_nonneg_left s (by positivity : 0≤(n:ℝ)^3),
    show 0≤(n:ℝ)^3*D*(log n)^2 by positivity]

#print axioms rated
#print axioms point
#print axioms terminal
end LocalLegendre.RunToyako
