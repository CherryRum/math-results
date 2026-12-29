import RunNamiSharp
noncomputable section
namespace LocalLegendre.RunNami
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
open RunClove RunThyme RunTulsi
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}
variable (F : ℕ → ContDiffBump (0:ℝ))
variable {L w : ℕ → ℝ}
variable {len : ℕ → ℕ}
variable {C : ℝ}

variable {A α : ℝ} {i : ℕ}

variable {u v z : ℝ} {q j : ℕ}

variable {J K : ℕ} {a b : ℝ} {P Q : ℕ → ℝ}

variable {m' : ℕ}

def half (j : ℕ) := (j:ℝ)+1/2
def cut (j : ℕ) := log (half j)

theorem half_pos (j : ℕ) : 0 < half j := by unfold half;positivity

theorem dist (x y W : ℝ) (p : 0 < x) (l : x ≤ y) (v : y ≤ W) :
    y-x ≤ W*(log y-log x) := by
  have q := p.trans_le l
  have f := one_sub_inv_le_log_of_pos (div_pos q p)
  rw [inv_div,log_div q.ne' p.ne'] at f
  have k := mul_le_mul_of_nonneg_left f q.le
  rw [mul_sub,mul_one,mul_div_cancel₀ _ q.ne'] at k
  exact k.trans (mul_le_mul_of_nonneg_right v (sub_nonneg.mpr (log_le_log p l)))

theorem away (p : 0 < N) (l : j < (2*N+4)^2) (v : n < (2*N+4)^2) (h : 0 < n) :
    1/(128*(N:ℝ)^2) ≤ |log n-cut j| := by
  have i : (1:ℝ) ≤ N := by exact_mod_cast p
  have m : ((2*(N:ℝ)+4)^2) ≤ 64*(N:ℝ)^2 := by nlinarith only [i]
  have b : (n:ℝ) ≤ 64*(N:ℝ)^2 := (show (n:ℝ) ≤ (2*(N:ℝ)+4)^2 by exact_mod_cast v.le).trans m
  have a : (j:ℝ)+1 ≤ 64*(N:ℝ)^2 :=
    (show (j:ℝ)+1 ≤ (2*(N:ℝ)+4)^2 by exact_mod_cast l).trans m
  have u : 0 < (n:ℝ) := by positivity
  have t : half j ≤ 64*(N:ℝ)^2 := by unfold half;linarith
  rw [cut,le_abs]
  rcases le_or_gt n j with y|y
  · have w : (n:ℝ) ≤ j := by exact_mod_cast y
    have z := dist _ _ _ u (by unfold half;linarith : (n:ℝ) ≤ half j) t
    right
    rw [neg_sub,div_le_iff₀ (by positivity)]
    unfold half at z ⊢
    linarith only [w,z]
  have w : (j:ℝ)+1 ≤ n := by exact_mod_cast y
  have z := dist _ _ _ (half_pos j) (by unfold half;linarith) b
  left
  rw [div_le_iff₀ (by positivity)]
  unfold half at z ⊢
  linarith only [w,z]

theorem separated_cut (p : 0 < N) (l : j < (2*N+4)^2) (v : n ∈ atoms N) :
    radiusAt N (depth N) ≤ |angle n-cut j| := by
  refine (fine p).trans ?_
  by_cases h : n = 0
  · subst n
    simpa only [angle,Nat.cast_zero,Real.log_zero,Nat.cast_one,Real.log_one] using
      away p l (by nlinarith : 1 < (2*N+4)^2) (by decide)
  exact away p l (mem_range.mp v) (by omega)

#print axioms half_pos
#print axioms dist
#print axioms away
#print axioms separated_cut
end LocalLegendre.RunNami
