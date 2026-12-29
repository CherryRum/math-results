import RunAkanCopies
noncomputable section
namespace LocalLegendre.RunAkan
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


theorem compare (l : J≤K) (t : s≤ h) :
    |discrepancy n J K-discrepancy n (J+s) (K+s)|≤ h*log n := by
  have e (j : ℕ) : 0≤RunYakushidake.count j (j+s) ∧ RunYakushidake.count j (j+s)≤(h:ℝ) := by
    have a := card_le_card (filter_subset Nat.Prime (Ioc j (j+s)))
    rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at a
    exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (a.trans t)⟩
  have p := RunSaroma.addCount l (Nat.le_add_right K s)
  have q := RunSaroma.addCount (Nat.le_add_right J s) (Nat.add_le_add_right l s)
  have x : |RunYakushidake.count J K-RunYakushidake.count (J+s) (K+s)|≤ h := by
    rw [abs_le]
    constructor <;> linarith only [p,q,(e J).1,(e J).2,(e K).1,(e K).2]
  have y := mul_le_mul_of_nonneg_right x (log_natCast_nonneg n)
  rw [←abs_of_nonneg (log_natCast_nonneg n),←abs_mul,abs_of_nonneg (log_natCast_nonneg n)] at y
  refine le_trans (le_of_eq (congrArg abs ?_)) y
  unfold discrepancy
  push_cast
  ring

theorem point (l : J≤K) (t : s≤ h) (q : h^2≤ w) :
    (discrepancy n J K)^2≤2*(discrepancy n (J+s) (K+s))^2+2*w*(log n)^2 := by
  have v := pow_le_pow_left₀ (abs_nonneg _) (compare (n:=n) l t) 2
  rw [sq_abs,mul_pow] at v
  linarith only [v,sq_nonneg (discrepancy n J K-2*discrepancy n (J+s) (K+s)),
    mul_le_mul_of_nonneg_right (by exact_mod_cast q : (h:ℝ)^2≤ w) (sq_nonneg (log n))]

#print axioms compare
#print axioms point
end LocalLegendre.RunAkan
