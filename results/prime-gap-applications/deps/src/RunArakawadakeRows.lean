import RunArakawadakeCover
noncomputable section
namespace LocalLegendre.RunArakawadake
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


theorem oneSum (f : Panel N w S R A B) (a : P⊆S) (g : ∀i∈P,R i=r) :
    ∑i∈P,rest (A i) (B i)≤(w:ℝ)*full r := by
  let U := residual (r^2) ((r+1)^2)
  let V (i : ℕ) := residual (A i) (B i)
  have h (i) (j : i∈P) :
      rest (A i) (B i)=∑m∈U,if m∈V i then wt m else 0 := by
    have k := sub (f.segments i (a j))
    rw [g i j] at k
    have z : U.filter (fun m => m∈V i)=V i := by
      ext m
      rw [mem_filter,and_iff_right_of_imp (show m∈V i → m∈U from fun l => k l)]
    rw [←sum_filter,z];rfl
  rw [sum_congr rfl h,sum_comm,full,rest,mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (overlap f P a m)) (wt_nonneg _)

theorem row (f : Panel N w S R A B) (a : P⊆S) (g : ∀i∈P,R i=r) :
    ∑i∈P,(rest (A i) (B i))^2≤ w*(full r)^2 := by
  have v (i) (j : i∈P) : (rest (A i) (B i))^2≤ full r*rest (A i) (B i) := by
    have y := cap (f.segments i (a j))
    rw [g i j] at y
    rw [sq]
    exact mul_le_mul_of_nonneg_right y (nonnegative _ _)
  apply le_trans (sum_le_sum v)
  rw [←mul_sum]
  have i : 0≤ full r := nonnegative _ _
  exact (mul_le_mul_of_nonneg_left (oneSum f a g) i).trans_eq (by ring)

theorem allRows (f : Panel N w S R A B) :
    ∑i∈S,(rest (A i) (B i))^2≤ w*∑r∈Ico N (2*N),(full r)^2 := by
  rw [←sum_fiberwise_of_maps_to f.rows,mul_sum]
  exact sum_le_sum fun r _ => row f (filter_subset _ _) (fun i t => (mem_filter.mp t).2)

#print axioms oneSum
#print axioms row
#print axioms allRows
end LocalLegendre.RunArakawadake
