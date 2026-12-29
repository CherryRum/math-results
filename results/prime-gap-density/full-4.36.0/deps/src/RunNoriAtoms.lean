import RunNoriDeficit
import Mathlib.NumberTheory.Chebyshev

/-! The total prime-power error over all disjoint prime-free intervals is bounded. -/
noncomputable section
namespace LocalLegendre.RunNori
open Finset Filter MeasureTheory PrimeGaps
open scoped Topology Classical ContDiff ComplexConjugate Real ArithmeticFunction
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {m : ℝ → ℂ} {T D E c h : ℝ} {S : Finset ℕ} {b x : ℕ → ℝ}
open PrimeGaps.PositiveSide
variable {k : ℝ → ℂ}
open Wings Real
variable {r n H M N : ℕ} {δ ε : ℝ}
variable {B : ℝ}
variable {G : ℝ} {s : ℕ}
open RunClove RunThyme
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}
variable (F : ℕ → ContDiffBump (0:ℝ))
variable {L w : ℕ → ℝ}
variable {len : ℕ → ℕ}
variable {C : ℝ}
open RunTulsi
variable {P Q X i j : ℕ} {q : ℕ → ℕ} {A R Y : ℝ}
variable {α ξ : ℝ} {J : ℕ}

def emptyInside (S : Finset ℕ) (q : ℕ → ℕ) :=
  ∀ i ∈ S, ∀ n : ℕ, i < n → n < q i → ¬n.Prime

theorem disjoint (g : shell X G q S) :
    (S:Set ℕ).PairwiseDisjoint (fun i => Ioo i (q i)) := by
  intro i hi j hj n
  apply disjoint_left.mpr
  intro r x y
  obtain ⟨a,b⟩ := mem_Ioo.mp x
  obtain ⟨c,d⟩ := mem_Ioo.mp y
  rcases lt_or_gt_of_ne n with l|l
  · exact (b.trans_le (g.2 i hi j hj l)).not_ge c.le
  exact (d.trans_le (g.2 j hj i hi l)).not_ge a.le

theorem paid_atoms (g : shell X G q S) (h : emptyInside S q) :
    ∑ i ∈ S, ∑ n ∈ Ioo i (q i), Λ n ≤ Chebyshev.psi X-Chebyshev.theta X := by
  rw [← sum_biUnion (disjoint g),Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro n l
  obtain ⟨i,v,k⟩ := mem_biUnion.mp l
  obtain ⟨a,b⟩ := mem_Ioo.mp k
  obtain ⟨p,_,c,_⟩ := g.1 i v
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨p.trans a,b.le.trans c⟩,h i v n a b⟩

theorem total_atoms (v : 0 < G) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X → ∀ (S : Finset ℕ) (q : ℕ → ℕ),
      shell X G q S → emptyInside S q → ∑ i ∈ S, atomsIn i (q i) ≤ C := by
  obtain ⟨C,c⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨√G*(|C|+1),by positivity,fun X p S q g h => ?_⟩
  have x : (0:ℝ) < X := by exact_mod_cast p
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr x)
  have k := (paid_atoms g h).trans (c X)
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left k (sqrt_nonneg G)) ?_)
  · unfold atomsIn
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i l
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro n m
    have a := (mem_Ioo.mp m).1
    have z := g.1 i l
    have t := (z.2.2.2).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a.le) v.le)
    have u := sqrt_le_sqrt t
    rw [sqrt_mul v.le] at u
    have y : 0 < √n := sqrt_pos.mpr (Nat.cast_pos.mpr (z.1.trans a))
    rw [Wings.wt,← mul_div_assoc,div_le_iff₀ y]
    linarith only [mul_le_mul_of_nonneg_right u (ArithmeticFunction.vonMangoldt_nonneg (n:=n))]
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self C)
    (show 0 ≤ √G * √X by positivity),show 0 ≤ √G*√X by positivity]

#print axioms disjoint
#print axioms paid_atoms
#print axioms total_atoms
end LocalLegendre.RunNori
