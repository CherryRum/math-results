import RunYakushidakeColumns
noncomputable section
namespace LocalLegendre.RunYakushidake
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}


variable {P₀ Q₀ : ℕ → ℝ}
theorem lOne (a : S.card≤ n) (h : 0<η) (v : 0< d)
    (p : (∑i∈S,(P₀ i)^2)≤η^2*n*(d:ℝ)^2) :
    (∑i∈S,|P₀ i|)≤η*n*d := by
  have j (i : ℕ) (_ : i∈S) :
      (2*η*d)*|P₀ i|≤(P₀ i)^2+(η*d)^2 := by
    nlinarith only [sq_nonneg (|P₀ i|-η*d),sq_abs (P₀ i)]
  have t := sum_le_sum j
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at t
  apply le_of_mul_le_mul_left _ (show 0<2*η*d by positivity)
  linarith only [t,p,mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr a) (sq_nonneg (η*d))]

theorem lTwo (h : η≤1) (e : 0<η)
    (p : (∑i∈S,(P₀ i)^2)≤η^2*n*(d:ℝ)^2) (q : (∑i∈S,(Q₀ i)^2)≤η^2*n*(d:ℝ)^2) :
    (∑i∈S,|P₀ i| * |Q₀ i|)≤η*n*(d:ℝ)^2 := by
  have j (i : ℕ) (_ : i∈S) :
      2*(|P₀ i| * |Q₀ i|)≤(P₀ i)^2+(Q₀ i)^2 := by
    nlinarith only [sq_nonneg (|P₀ i|-|Q₀ i|),sq_abs (P₀ i),sq_abs (Q₀ i)]
  have t := sum_le_sum j
  rw [←mul_sum,sum_add_distrib] at t
  linarith only [t,p,q,mul_le_mul_of_nonneg_right
    (pow_le_of_le_one e.le h (by norm_num : (2:ℕ)≠0)) (show 0≤(n:ℝ)*(d:ℝ)^2 by positivity)]

#print axioms lOne
#print axioms lTwo
end LocalLegendre.RunYakushidake
