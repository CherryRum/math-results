import RunYakushidakeProduct
import RunYakushidakeNorm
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


theorem size (n F : ℕ) : (band n F).card≤ n := by
  rw [band,Nat.card_Ioc]
  exact Nat.sub_le _ _

theorem transfer (g : Fits n F K d a b) (e : 0<η) (h : η≤1) (v : 1≤η*d)
    (p : (∑i∈band n F,(first n d i-d)^2)≤η^2*n*(d:ℝ)^2)
    (q : (∑i∈band n F,(second n a b i-length a b i)^2)≤η^2*n*(d:ℝ)^2) :
    |mass n F d a b-(band n F).card*(d*((b:ℝ)-a))|≤
    ((scale F K:ℝ)+3)*η*(n:ℝ)^2*(d:ℝ)^2 := by
  let P₀ := fun i => first n d i-d
  let Q₀ := fun i => second n a b i-length a b i
  have c := size n F
  have t := lOne (P₀:=P₀) c e g.shift p
  have u := lOne (P₀:=Q₀) c e g.shift q
  have z := lTwo (P₀:=P₀) (Q₀:=Q₀) h e p q
  unfold mass
  rw [←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun i j => expand g j (first n d i) (second n a b i))
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
    sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left t
    (show 0≤(n:ℝ)*scale F K*d by positivity),
    mul_le_mul_of_nonneg_left u (show 0≤(n:ℝ)*d by positivity),
    mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr c) (show 0≤(n:ℝ)*d by positivity),
    mul_le_mul_of_nonneg_right v (show 0≤(n:ℝ)^2*d by positivity)]

#print axioms size
#print axioms transfer
end LocalLegendre.RunYakushidake
