import RunNoriScale

/-! The cost of using all reference radii is an endpoint difference of cubes. -/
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

theorem step (v : 0 < j) (b : 0 < B) (c : 0 < C) (w : j+1 ≤ X) :
    3*B * (((j+1:ℕ):ℝ)⁻¹ * tax B C X (j+1)^2) ≤ tax B C X j^3 - tax B C X (j+1)^3 := by
  have p : 0 < (j:ℝ) := by exact_mod_cast v
  have u : 0 < ((j+1:ℕ):ℝ) := by positivity
  have q : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have k : 1 ≤ tick X (j+1) := (one_le_div u).mpr (Nat.cast_le.mpr w)
  have l : 0 ≤ tax B C X (j+1) := add_nonneg (mul_nonneg b.le (log_nonneg k)) c.le
  have m : ((j+1:ℕ):ℝ)⁻¹ ≤ log (j+1:ℕ)-log j := by
    simpa only [Nat.cast_one,one_div] using RunTulsi.log_width v 1
  have y : tax B C X (j+1) + B*((j+1:ℕ):ℝ)⁻¹ ≤ tax B C X j := by
    rw [tax,tax,tick,tick,log_div q.ne' u.ne',log_div q.ne' p.ne']
    linarith only [mul_le_mul_of_nonneg_left m b.le]
  have h := pow_le_pow_left₀ (by positivity) y 3
  linarith only [h,mul_nonneg l (sq_nonneg (B*((j+1:ℕ):ℝ)⁻¹)),
    pow_nonneg (show 0 ≤ B*((j+1:ℕ):ℝ)⁻¹ by positivity) 3]

def bill (B C : ℝ) (X J : ℕ) :=
  (B*log X+C)^2 + ((B*log X+C)^3-tax B C X J^3)/(3*B)

theorem telescope (b : 0 < B) (c : 0 < C) (v : 0 < J) (w : J ≤ X) :
    ∑ j ∈ Icc 1 J, (j:ℝ)⁻¹ * tax B C X j^2 ≤ bill B C X J := by
  unfold bill
  induction J with
  | zero => omega
  | succ j h =>
    by_cases t : j = 0
    · subst j
      simp [tax,tick]
    have r : 0 < j := by omega
    have f := h r (by omega)
    have z := (le_div_iff₀' (by positivity : 0 < 3*B)).mpr (step r b c w)
    rw [show Icc 1 (j+1) = insert (j+1) (Icc 1 j) from by
      ext i; rw [mem_insert,mem_Icc,mem_Icc];omega,sum_insert (by simp)]
    simp only [div_eq_mul_inv] at z f ⊢
    linarith only [z,f]

#print axioms step
#print axioms telescope
end LocalLegendre.RunNori
