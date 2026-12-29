import RunHaruGram
import RunKazeMany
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

def pad (N : ℕ) : ℝ := 1/(2*N)
def localAt (N r : ℕ) (u : ℝ) :=
  2*log r - pad N ≤ u ∧ u ≤ 2*log (r+1:ℕ) + pad N

theorem far_pole (a : φ.rOut+ψ.rOut ≤ h) (v : exp h ≤ 8)
    {z : ℂ} (q : ‖z‖ ≤ 1/2) : ‖transform (translate (kernel φ ψ) (-h)) z‖ ≤ 8 := by
  let k := translate (kernel φ ψ) (-h)
  have l : L1 k = 1 := by rw [L1_shift,RunTulsi.mass]
  change ‖∫ u : ℝ, k u * Complex.exp (Complex.I*z*u)‖ ≤ 8
  refine (norm_integral_le_integral_norm _).trans ?_
  have e : (∫ u : ℝ, ‖k u‖*8) = 8 := by rw [integral_mul_const,← L1,l,one_mul]
  rw [← e]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((((smooth_test φ ψ).shift (-h)).integ.norm).mul_const 8) (Eventually.of_forall fun u => ?_)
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

theorem far_cross (a : φ.rOut+ψ.rOut ≤ h) (v : exp h ≤ 8) :
    readout (kernel φ ψ) h ≤ 16 := by
  have t : RightSided (translate (kernel φ ψ) (-h)) := by
    intro u i
    exact endpt φ ψ (le_trans (by linarith : φ.rOut+ψ.rOut ≤ -(u + -h)) (neg_le_abs _))
  refine (poles_only ((smooth_test φ ψ).shift _) t (fun _ => kernel_nonneg φ ψ _)).trans ?_
  linarith only [far_pole φ ψ a v (by norm_num : ‖Complex.I/2‖ ≤ 1/2),
    far_pole φ ψ a v (by norm_num : ‖-Complex.I/2‖ ≤ 1/2)]



theorem width (p : 0 < N) (v : 4*(N:ℝ) ≤ T) :
    2/T ≤ pad N := by
  have k : 0 < T := lt_of_lt_of_le (by positivity) v
  rw [pad,div_le_div_iff₀ k (by positivity)]
  linarith

theorem apart (p : 4 ≤ N) (l : N ≤ r) (j : r+4 ≤ s) (h : s < 2*N)
    (a : localAt N r u) (b : localAt N s v) :
    pad N ≤ v-u ∧ exp (v-u) ≤ 8 := by
  have n : (4:ℝ) ≤ N := by exact_mod_cast p
  have t : (0:ℝ)<N := by linarith
  have z : 2*pad N ≤ 1/2 := by
    rw [pad,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  constructor
  · have g := log_step (by omega : 0 < r+1) (by omega : r+1 ≤ s) h.le
    have y : (r:ℝ)+4 ≤ s := by exact_mod_cast j
    have w : 3*pad N ≤ log s-log (r+1:ℕ) := by
      rw [pad,← mul_div_assoc,div_le_iff₀ (by positivity)]
      rw [Nat.cast_mul,Nat.cast_ofNat] at g
      have d : ((r+1:ℕ):ℝ)+3 ≤ s := by push_cast;linarith
      linarith only [g,d]
    have i : 0 ≤ pad N := by unfold pad;positivity
    linarith only [w,i,a.2,b.1]
  have hr : 0 < r := by omega
  have k := log_le_log (Nat.cast_pos.mpr (by omega : 0 < s+1))
    (Nat.cast_le.mpr (show s+1 ≤ 2*r by omega))
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at k
  rw [← exp_log (by norm_num : (0:ℝ)<8),exp_le_exp,
    show (8:ℝ) = 2^3 by norm_num,log_pow,Nat.cast_ofNat]
  linarith only [k,z,a.1,b.2,Real.log_two_gt_d9]

#print axioms far_pole
#print axioms far_cross
#print axioms width
#print axioms apart
end LocalLegendre.RunNami
