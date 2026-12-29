import RunHaruPlateau
noncomputable section
namespace LocalLegendre.RunHaru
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

theorem place (p : 4 ≤ r) : 1+2/(r:ℝ) ≤ spot 1 r ∧
    spot 1 r+2/(r:ℝ) ≤ 2*log (r+2:ℕ) := by
  have v : (4:ℝ) ≤ r := by exact_mod_cast p
  have t : 0 < (r:ℝ) := by linarith
  unfold spot
  constructor
  · have j : 2/(r:ℝ) ≤ 1/2 := by rw [div_le_iff₀ t];linarith
    have g := log_le_log (by norm_num : (0:ℝ)<2^2)
      (show (2:ℝ)^2 ≤ r by linarith)
    rw [log_pow,Nat.cast_ofNat] at g
    linarith only [Real.log_two_gt_d9,g,j,
      log_le_log t (Nat.cast_le.mpr (Nat.le_succ r))]
  have l := log_step (by omega : 0 < r) (Nat.le_add_right r 2) le_rfl
  have u := log_step (by omega : 0 < r+1) (by omega : r+1 ≤ r+2) le_rfl
  have y : (0:ℝ)<(r+2:ℕ) := by positivity
  have d : 2/(r:ℝ) ≤ 3/(r+2:ℕ) := by
    rw [div_le_div_iff₀ t y]
    push_cast;linarith
  rw [← le_sub_iff_add_le']
  refine d.trans ((div_le_iff₀ y).mpr ?_)
  push_cast at l u ⊢
  linarith only [l,u]

theorem support (p : 4 ≤ r) (w : φ.rOut+ψ.rOut ≤ 2/(r:ℝ))
    {x : ℝ} (q : target φ ψ r 1 x ≠ 0) :
    1 < x ∧ x < 2*log (r+2:ℕ) := by
  have k : |x + -spot 1 r| < φ.rOut+ψ.rOut :=
    lt_of_not_ge (fun h => q (endpt φ ψ h))
  obtain ⟨y,z⟩ := abs_lt.mp k
  have g := place p
  constructor <;> linarith only [w,g.1,g.2,y,z]

theorem upper (p : 4 ≤ r) (w : φ.rOut+ψ.rOut ≤ 2/(r:ℝ)) :
    (mainTerm (target φ ψ r 1)).re ≤ (r+2:ℕ) := by
  let k := target φ ψ r 1
  have h : Test k := (smooth_test φ ψ).shift _
  have l : Integrable (fun y : ℝ => k y * (exp (y/2) : ℂ)) :=
    (h.diff.continuous.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_id.div_const 2)))).integrable_of_hasCompactSupport
        h.supp.mul_right
  rw [← mul_one ((r+2:ℕ):ℝ),← area φ ψ r 1,L1,← integral_const_mul,mainTerm]
  refine le_trans (integral_re l).symm.le ?_
  refine integral_mono l.re (h.integ.norm.const_mul ((r+2:ℕ):ℝ)) (fun y => ?_)
  change (k y * (exp (y/2) : ℂ)).re ≤ ((r+2:ℕ):ℝ)*‖k y‖
  by_cases g : k y = 0
  · simp [g]
  have f := (support φ ψ p w g).2
  have e : exp (y/2) ≤ (r+2:ℕ) := (le_log_iff_exp_le (by positivity)).mp (by linarith)
  have a₁ : ‖k y‖ = (k y).re := kernel_norm φ ψ _
  rw [a₁,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    mul_comm ((r+2:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_left e (kernel_nonneg φ ψ _)

#print axioms place
#print axioms support
#print axioms upper
end LocalLegendre.RunHaru
