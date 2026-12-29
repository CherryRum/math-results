import RunNamiGrid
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

def shape (φ : ContDiffBump (0:ℝ)) (t : ℝ) := (kernel φ φ (-t)).re
def sample (φ : ContDiffBump (0:ℝ)) (u : ℝ) := translate (kernel φ φ) (-u)
def atoms (N : ℕ) := range ((2*N+4)^2)
def angle (n : ℕ) := log n

theorem normalized (d : 0 < h) (a : φ.rOut+φ.rOut ≤ h) : RunKaze.Shape (shape φ) h := by
  refine ⟨d,Complex.continuous_re.comp ((smooth_test φ φ).diff.continuous.comp continuous_neg),
    fun _ => kernel_nonneg φ φ _,?_,?_⟩
  · intro t y
    rw [shape,endpt _ _ (by rw [abs_neg];exact a.trans y)]
    rfl
  have w := RunTulsi.mass φ φ
  simp only [L1,kernel_norm] at w
  have j := integral_sub_left_eq_self (fun t => (kernel φ φ t).re) volume 0
  simpa only [shape,zero_sub] using j.trans w

theorem band (p : 8 ≤ N) (l : N ≤ r) (j : r < 2*N) :
    1 ≤ 2*log (r-3:ℕ) ∧
    log (r-3:ℕ) + pad N ≤ log r ∧ log (r+1:ℕ) + pad N ≤ log (r+4:ℕ) := by
  have a := log_step (by omega : 0 < r-3) (by omega : r-3 ≤ r) (by omega : r ≤ 3*N)
  have b := log_step (by omega : 0 < r+1) (by omega : r+1 ≤ r+4) (by omega : r+4 ≤ 3*N)
  have x : log 2 ≤ log (r-3:ℕ) := log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast (show 2 ≤ r-3 by omega))
  have v : 0 < N := by omega
  have c : 3*(N:ℝ)*pad N = 3/2 := by unfold pad;field_simp
  have y : (r:ℝ)-((r-3:ℕ):ℝ) = 3 := by rw [Nat.cast_sub (by omega)];push_cast;ring
  have z : ((r+4:ℕ):ℝ)-((r+1:ℕ):ℝ) = 3 := by push_cast;ring
  rw [Nat.cast_mul,Nat.cast_ofNat,y] at a
  rw [Nat.cast_mul,Nat.cast_ofNat,z] at b
  refine ⟨by linarith only [x,log_two_gt_d9],?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*(N:ℝ))
    linarith only [a,c]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*(N:ℝ))
  linarith only [b,c]

theorem bounds (p : 8 ≤ N) (l : N ≤ r) (j : r < 2*N)
    (a : φ.rOut+φ.rOut ≤ pad N) (b : localAt N r u)
    (e : sample φ u v ≠ 0) :
    1 < v ∧ 2*log (r-3:ℕ) < v ∧ v < 2*log (r+4:ℕ) := by
  have w : |v + -u| < pad N := (lt_of_not_ge fun h => e (endpt φ φ h)).trans_le a
  obtain ⟨i,k⟩ := abs_lt.mp w
  obtain ⟨t,y,z⟩ := band p l j
  exact ⟨by linarith [b.1],by linarith [b.1],by linarith [b.2]⟩

#print axioms normalized
#print axioms band
#print axioms bounds
end LocalLegendre.RunNami
