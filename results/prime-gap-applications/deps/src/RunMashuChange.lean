import RunHokendakeResult
import RunSaromaResult
noncomputable section
namespace LocalLegendre.RunMashu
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


def tame (n F w : ℕ) := 0< log n ∧ 2*log F≤ log n ∧
    4*w*(log F)^2≤(log n)^4

theorem near (p : 0< n) (f : 0<F) (l : n≤F*J) (u : J≤F*n) :
    |log n-log J|≤ log F := by
  have q : 0<J := by by_contra! e;rw [show J=0 by omega,mul_zero] at l;omega
  have a := log_le_log (by positivity : 0<(n:ℝ)) (Nat.cast_le.mpr l)
  have b := log_le_log (by positivity : 0<(J:ℝ)) (Nat.cast_le.mpr u)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at a b
  rw [abs_le]
  constructor <;> linarith only [a,b]

theorem perturb (g : tame n F w) (v : |log n-log J|≤ log F)
    (i : J≤K) (u : K≤J+w) :
    (discrepancy n J K-log n*diff J K)^2≤(w:ℝ)*(log n)^2 := by
  obtain ⟨x,y,z⟩ := g
  have a : log n≤2*log J := by linarith only [y,(abs_le.mp v).2]
  have p : 0< log J := by linarith only [a,x]
  have t : discrepancy n J K-log n*diff J K=((K:ℝ)-J)*(log n-log J)/log J := by
    unfold discrepancy diff RunYakushidake.count RunNami.candidates
    field_simp
    ring
  rw [t,div_pow,div_le_iff₀ (by positivity),mul_pow]
  have h : 0≤(K:ℝ)-J := sub_nonneg.mpr (by exact_mod_cast i)
  have l : (K:ℝ)-J≤ w := by linarith only [show (K:ℝ)≤J+(w:ℝ) by exact_mod_cast u]
  have m := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at m
  have b := mul_le_mul (pow_le_pow_left₀ h l 2) m (by positivity) (by positivity)
  linarith only [b,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) w),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x.le a 2)
      (by positivity : 0≤(w:ℝ)*(log n)^2)]

theorem point (g : tame n F w) (v : |log n-log J|≤ log F) (i : J≤K) (u : K≤J+w) :
    (discrepancy n J K)^2≤2*(log n)^2*(diff J K)^2+2*w*(log n)^2 := by
  linarith only [perturb g v i u,sq_nonneg (discrepancy n J K-2*log n*diff J K)]

#print axioms near
#print axioms perturb
#print axioms point
end LocalLegendre.RunMashu
