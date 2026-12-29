import RunNamiIntegers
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

theorem log_next (p : 1 ≤ r) :
    log (r+1:ℕ) ≤ log r + 1/r := by
  have y : (0:ℝ) < r := by exact_mod_cast p
  have t := log_le_sub_one_of_pos (by positivity : 0 < ((r+1:ℕ):ℝ)/r)
  rw [log_div (by positivity) y.ne'] at t
  rw [show ((r+1:ℕ):ℝ)/r - 1 = 1/(r:ℝ) by push_cast;field_simp;ring] at t
  linarith only [t]

theorem tall (d : 4 ≤ r) : 1 ≤ log r ∧ log (r+1:ℕ) ≤ 2*log r := by
  have t := log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ r by exact_mod_cast d)
  rw [log_pow,Nat.cast_ofNat] at t
  have g := log_le_log (by positivity : (0:ℝ) < (r+1:ℕ))
    (show ((r+1:ℕ):ℝ) ≤ (r:ℝ)^2 by exact_mod_cast (show r+1 ≤ r^2 by nlinarith))
  rw [log_pow,Nat.cast_ofNat] at g
  exact ⟨by linarith only [t,log_two_gt_d9],g⟩

theorem bin (d : 4 ≤ r) (a b : ℕ) (h : r^2 ≤ a) (j : b ≤ a+r) (k : a ≤ (r+1)^2) :
    light a b (128*(log r)^2/r) := by
  intro P w
  have v : (r:ℝ)^2 ≤ a := by exact_mod_cast h
  have l : (r:ℝ) ≤ √a := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr v
  have t : (2:ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by nlinarith)
  have g : ∀ n ∈ P, Box a n := by
    intro n e
    exact ⟨Nat.cast_lt.mpr (w n e).1,
      (show (n:ℝ) ≤ a+r by exact_mod_cast (w n e).2.1.trans j).trans (by linarith)⟩
  have u := high_weight t P g (fun n e => (w n e).2.2)
  have z := log_le_log (by linarith : (0:ℝ) < a)
    (show (a:ℝ) ≤ ((r+1:ℕ):ℝ)^2 by exact_mod_cast k)
  rw [log_pow,Nat.cast_ofNat] at z
  have f := pow_le_pow_left₀ (log_natCast_nonneg a)
    (show log a ≤ 4*log r by linarith only [z,(tall d).2]) 2
  have y : 0 < r := by omega
  refine u.trans ?_
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) (by linarith only [f]) (by positivity) l

theorem higher (d : 4 ≤ r) : light (r^2) ((r+1)^2) (384*(log r)^2/r) := by
  rw [show 384*(log r)^2/(r:ℝ) = 128*(log r)^2/r+128*(log r)^2/r+128*(log r)^2/r by ring]
  exact join_light (join_light
    (bin d _ (r^2+r) le_rfl le_rfl (by nlinarith))
    (bin d _ (r^2+r+r) (by omega) le_rfl (by nlinarith)))
      (bin d _ _ (by omega) (by nlinarith) (by nlinarith))

#print axioms log_next
#print axioms tall
#print axioms bin
#print axioms higher
end LocalLegendre.RunNami
