import RunNoriScale

/-! Summing the positive parts over the width parameter recovers the second moment.
Rounding costs only the sum of the relative widths. -/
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

theorem progression (n : ℕ) (x : ℝ) :
    2 * (∑ j ∈ Icc 1 n, (x-j)) = n * (2*x-n-1) := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [show Icc 1 (n+1) = insert (n+1) (Icc 1 n) from by
      ext i;rw [mem_insert,mem_Icc,mem_Icc];omega,
      sum_insert (by simp),mul_add,h,Nat.cast_succ]
    ring

theorem triangle (p : 0 ≤ R) (y : R ≤ J) :
    R^2-R ≤ 2*(∑ j ∈ Icc 1 J, max (R-j) 0) := by
  let n := ⌊R⌋₊
  have a : (n:ℝ) ≤ R := Nat.floor_le p
  have b : R < (n:ℝ)+1 := Nat.lt_floor_add_one R
  have l : (∑ j ∈ Icc 1 n, (R-j)) ≤ ∑ j ∈ Icc 1 J, max (R-j) 0 := by
    have u : Icc 1 n ⊆ Icc 1 J := Icc_subset_Icc le_rfl (Nat.cast_le.mp (a.trans y))
    refine le_trans (sum_le_sum fun j _ => le_max_left _ (0:ℝ))
      (sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => le_max_right _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2))
  rw [progression]
  linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b.le)]

theorem triangle_scaled (p : 0 < X) (a : 0 < α) (f : 0 ≤ R) (m : X*R ≤ α*J) :
    R^2-α/X*R ≤ 2*α/X*(∑ j ∈ Icc 1 J, max (R-α*(j/X)) 0) := by
  have v : 0 < (X:ℝ) := by exact_mod_cast p
  let z := X*R/α
  have l := triangle (show 0 ≤ z by unfold z;positivity) ((div_le_iff₀' a).mpr m)
  have e (j : ℕ) : max (R-α*(j/X)) 0 = α/X*max (z-j) 0 := by
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ α/X),mul_zero]
    congr 1
    unfold z
    field_simp
  simp only [e,← mul_sum]
  calc
    _ = (α/X)^2*(z^2-z) := by unfold z;field_simp
    _ ≤ (α/X)^2*(2*(∑ j ∈ Icc 1 J, max (z-j) 0)) := mul_le_mul_of_nonneg_left l (sq_nonneg _)
    _ = _ := by ring

theorem weight_sq (p : 0 < P) (e : P < Q) (h : P ≤ X) : weight P Q ^ 2 ≤ X := by
  have n : 0 ≤ atomsIn P Q := sum_nonneg fun _ _ => wt_nonneg _
  have z := (near p e).1
  have v : weight P Q ≤ √P := max_le (by
    unfold deficit
    linarith only [mul_nonneg (show 0 ≤ 2/rad P Q by positivity) n]) (sqrt_nonneg _)
  exact (pow_le_pow_left₀ (le_max_right _ _) v 2).trans
    ((sq_sqrt (Nat.cast_nonneg _)).trans_le (Nat.cast_le.mpr h))

def energy (P Q : ℕ) := (rad P Q * weight P Q)^2

theorem recover (p : 0 < X) (a : 0 < α) (f : 0 < P) (g : P < Q) (k : Q ≤ X)
    (m : X*rad P Q ≤ α*J) :
    energy P Q ≤ α/2*(∑ j ∈ Icc 1 J, due X j α P Q) + α*rad P Q := by
  have v : 0 < (X:ℝ) := by exact_mod_cast p
  have l := (near f g).1
  have y := mul_le_mul_of_nonneg_right (triangle_scaled p a l.le m) (sq_nonneg (weight P Q))
  have b : α/X*rad P Q*weight P Q^2 ≤ α*rad P Q := by
    refine (mul_le_mul_of_nonneg_left (weight_sq f g (g.le.trans k))
      (show 0 ≤ α/X*rad P Q by positivity)).trans_eq ?_
    field_simp
  simp only [energy,due,← mul_sum]
  simp only [div_eq_mul_inv] at b y ⊢
  linarith only [b,y]

#print axioms progression
#print axioms triangle
#print axioms triangle_scaled
#print axioms weight_sq
#print axioms recover
end LocalLegendre.RunNori
