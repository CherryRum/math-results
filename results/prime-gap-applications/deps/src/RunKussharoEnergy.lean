import RunAbashiriResult
noncomputable section
namespace LocalLegendre.RunKussharo
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (band count first second length mass Fits scale)
variable {G Z : ℕ → ℝ}

open RunSaroma (fluct centered meanLine raw inner rightEnd leftEnd floorLoss discrepancy jump interior)

open RunAbashiri (mixed unitCost Frame)


def low (n F d : ℕ) (C : ℝ) :=
  ∑i∈band n F,(fluct n d i)^2≤C*n*d*(log n)^2
def high (n F d a : ℕ) (C : ℝ) :=
  ∑i∈inner n F d,((i:ℝ)*jump n a d i)^2≤C*(n:ℝ)^3*d*(log n)^2
def finalCost (n F d a b : ℕ) (C : ℝ) :=
  ∑i∈band n F,(raw n a b i)^2≤C*(n:ℝ)^3*d*(log n)^2

theorem pair (p : 0< n)
    (l : ∑i∈S,(Z i)^2≤C*n*d*(log n)^2)
    (u : ∑i∈S,(G i)^2≤C*(n:ℝ)^3*d*(log n)^2) :
    |∑i∈S,Z i*G i|≤C*unitCost n d := by
  have t (i) (_ : i∈S) :
      2*n*|Z i*G i|≤(n:ℝ)^2*(Z i)^2+(G i)^2 := by
    rw [abs_mul]
    have y := sq_nonneg ((n:ℝ)*|Z i|-|G i|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at y
    linarith only [y]
  have v := sum_le_sum t
  rw [←mul_sum,sum_add_distrib,←mul_sum] at v
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0<2*(n:ℝ))
  unfold unitCost
  linarith only [v,u,mul_le_mul_of_nonneg_left l (sq_nonneg (n:ℝ))]

theorem oscillation (p : 0< n) (l : low n F d C) (h : high n F d a C) :
    |mixed n F d a|≤C*unitCost n d := by
  apply pair p _ h
  exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) l

theorem endLayer (p : 0< n) (l : low n F d C) (y : finalCost n F d a b C) :
    |centered n F d a b|≤C*unitCost n d := by
  rw [RunSaroma.centered_eq]
  exact pair p l y

#print axioms pair
#print axioms oscillation
#print axioms endLayer
end LocalLegendre.RunKussharo
