import RunNoriAtoms
import RunNoriRecover

/-! Convert the spectral deficit to the actual squared gap without a factor in the leading constant. -/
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

def error (P Q : ℕ) := 2*rad P Q+2*atomsIn P Q
def massGap (P Q : ℕ) := (rad P Q*√P)^2

theorem nonneg (p : 0 < P) (t : P < Q) : 0 ≤ error P Q := by
  have v := (near p t).1
  have l : 0 ≤ atomsIn P Q := sum_nonneg fun _ _ => wt_nonneg _
  unfold error
  positivity

theorem restored (p : 0 < P) (t : P < Q) :
    rad P Q*√P ≤ rad P Q*weight P Q + error P Q := by
  have v := (near p t).1
  have h := mul_le_mul_of_nonneg_left (le_max_left (deficit P Q) 0) v.le
  change rad P Q*deficit P Q ≤ rad P Q*weight P Q at h
  rw [deficit,mul_sub,mul_sub,← mul_assoc, mul_div_cancel₀ _ v.ne'] at h
  unfold error
  linarith only [h]

theorem squared (p : 0 < P) (t : P < Q) (e : 0 < ε) :
    massGap P Q ≤ (1+ε)*energy P Q+(1+1/ε)*error P Q^2 := by
  have r := (near p t).1
  refine (pow_le_pow_left₀ (mul_nonneg r.le (sqrt_nonneg _)) (restored p t) 2).trans ?_
  unfold energy
  field_simp
  linarith only [sq_nonneg (ε*(rad P Q * weight P Q)-error P Q)]

theorem net (g : 0 < G) (e : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X → ∀ (S : Finset ℕ) (q : ℕ → ℕ),
      shell X G q S → emptyInside S q →
      ∑ i ∈ S, massGap i (q i) ≤ (1+ε)*(∑ i ∈ S, energy i (q i))+C := by
  obtain ⟨C,c,j⟩ := total_atoms g
  refine ⟨(1+1/ε)*(2*G+2*C)^2,by positivity,fun X p S q f h => ?_⟩
  have l (i) (v : i ∈ S) := nonneg (f.1 i v).1 (f.1 i v).2.1
  have t : ∑ i ∈ S, error i (q i) ≤ 2*G+2*C := by
    simp only [error,sum_add_distrib,← mul_sum]
    linarith only [volume_bound p g f,j X p S q f h]
  have s : ∑ i ∈ S, error i (q i)^2 ≤ (2*G+2*C)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg l) t 2)
    rw [sq,sum_mul]
    apply sum_le_sum
    intro i v
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum l v) (l i v)
  refine (sum_le_sum (fun i v => squared (f.1 i v).1 (f.1 i v).2.1 e)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left s (by positivity)) _

#print axioms nonneg
#print axioms restored
#print axioms squared
#print axioms net
end LocalLegendre.RunNori
