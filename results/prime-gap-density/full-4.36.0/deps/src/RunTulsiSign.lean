import RunTulsiGram

/-! Uniform upper bound for the off-diagonal without a positive spectrum assumption. -/
noncomputable section
namespace LocalLegendre.RunTulsi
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

theorem pole (a : φ.rOut+ψ.rOut ≤ h) (v : exp h ≤ 4)
    {z : ℂ} (q : ‖z‖ ≤ 1/2) : ‖transform (translate (kernel φ ψ) (-h)) z‖ ≤ 4 := by
  let k := translate (kernel φ ψ) (-h)
  have l : L1 k = 1 := by rw [L1_shift,mass]
  change ‖∫ u : ℝ, k u * Complex.exp (Complex.I*z*u)‖ ≤ 4
  refine (norm_integral_le_integral_norm _).trans ?_
  have e : (∫ u : ℝ, ‖k u‖*4) = 4 := by rw [integral_mul_const,← L1,l,one_mul]
  rw [← e]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((((smooth_test φ ψ).shift (-h)).integ.norm).mul_const 4) (Eventually.of_forall fun u => ?_)
  by_cases n : k u = 0
  · simp [n]
  have y : |u + -h| < h := (lt_of_not_ge fun j => n (endpt φ ψ j)).trans_le a
  obtain ⟨y₁,y₂⟩ := abs_lt.mp y
  dsimp only
  rw [norm_mul,Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left ((exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)).trans v)
    (norm_nonneg _)
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right q (abs_nonneg _)).trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ u)]
  linarith

theorem cross_bound (a : φ.rOut+ψ.rOut ≤ h) (v : exp h ≤ 4) :
    readout (kernel φ ψ) h ≤ 8 := by
  have t : RightSided (translate (kernel φ ψ) (-h)) := by
    intro u i
    exact endpt φ ψ (le_trans (by linarith : φ.rOut+ψ.rOut ≤ -(u + -h)) (neg_le_abs _))
  refine (poles_only ((smooth_test φ ψ).shift _) t (fun _ => kernel_nonneg φ ψ _)).trans ?_
  linarith only [pole φ ψ a v (by norm_num : ‖Complex.I/2‖ ≤ 1/2),
    pole φ ψ a v (by norm_num : ‖-Complex.I/2‖ ≤ 1/2)]

theorem log_width (i : 0 < r) (H : ℕ) :
    (H:ℝ)/(r+H:ℕ) ≤ log (r+H:ℕ)-log r := by
  have p : 0 < ((r+H:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < r+H)
  rw [div_le_iff₀ p,mul_comm]
  simpa only [Nat.cast_add,add_sub_cancel_left] using log_step i (Nat.le_add_right r H) le_rfl

variable {J : ℕ}

theorem forward (a : φ.rOut ≤ (H:ℝ)/(r+H:ℕ)) (b : ψ.rOut ≤ (J:ℝ)/(s+J:ℕ))
    (i : 0 < r) (j : r+H ≤ s) (u : s+J ≤ 2*r) :
    readout (kernel ψ φ) (spot J s - spot H r) ≤ 8 := by
  have v : 0 < s := by omega
  have w : 0 < ((r+H:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < r+H)
  have d : 0 < (r:ℝ) := by exact_mod_cast i
  apply cross_bound
  · unfold spot
    linarith only [a,b,log_width i H,log_width v J,log_le_log w (Nat.cast_le.mpr j)]
  have e := log_le_log (Nat.cast_pos.mpr (by omega : 0 < s+J)) (Nat.cast_le.mpr u)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) d.ne'] at e
  have m := log_le_log (Nat.cast_pos.mpr v) (Nat.cast_le.mpr (Nat.le_add_right s J))
  have n := log_le_log d (Nat.cast_le.mpr (Nat.le_add_right r H))
  rw [← exp_log (by norm_num : (0:ℝ) < 4),exp_le_exp,
    show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  unfold spot
  linarith only [e,m,n]

#print axioms pole
#print axioms cross_bound
#print axioms log_width
#print axioms forward
end LocalLegendre.RunTulsi
