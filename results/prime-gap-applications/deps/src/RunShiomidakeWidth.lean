import RunAinodakeResult
noncomputable section
namespace LocalLegendre.RunShiomidake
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


def depthAt (w : ℕ) := depth (2*w)
def spanAt (w j : ℕ) := (w:ℝ)/2^j

theorem start (w : ℕ) : spanAt w 0=(w:ℝ) := by simp [spanAt]

theorem middle (w j : ℕ) : spanAt w j=2*spanAt w (j+1) := by
  unfold spanAt
  rw [pow_succ]
  field_simp

theorem last (p : 0< w) :
    1/256≤ spanAt w (depthAt w) ∧ spanAt w (depthAt w)≤1/128 := by
  have t := RunNami.last (show 0<2*w by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,←show depthAt w=depth (2*w) from rfl] at t
  unfold spanAt
  rw [div_le_div_iff₀ (by norm_num) (by positivity),div_le_div_iff₀ (by positivity) (by norm_num)]
  constructor <;> linarith only [t.1,t.2]

theorem size (n : 8≤N) (p : 0< w) (q : 4*w≤N) (h : j≤ depthAt w) :
    Size N (spanAt w j) := by
  have a : spanAt w (depthAt w)≤ spanAt w j := by
    unfold spanAt
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h)
  have b : spanAt w j≤ w := div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  exact ⟨n,(last p).1.trans a,by linarith only [b,show 4*(w:ℝ)≤N by exact_mod_cast q]⟩

theorem fine (n : 0<N) (p : 0< w) (a : J<(2*N+4)^2) (v : m∈atoms N) :
    rad N (spanAt w (depthAt w))≤|angle m-cut J| := by
  have y : rad N (spanAt w (depthAt w))≤1/(128*(N:ℝ)^2) := by
    rw [rad,← div_div]
    exact div_le_div_of_nonneg_right (last p).2 (sq_nonneg _)
  refine y.trans ?_
  by_cases h : m=0
  · subst m
    simpa only [angle,Nat.cast_zero,Real.log_zero,Nat.cast_one,Real.log_one] using
      away n a (by nlinarith : 1<(2*N+4)^2) (by decide)
  exact away n a (mem_range.mp v) (by omega)

#print axioms start
#print axioms middle
#print axioms last
#print axioms size
#print axioms fine
end LocalLegendre.RunShiomidake
