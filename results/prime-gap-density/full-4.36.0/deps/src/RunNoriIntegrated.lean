import RunNoriTelescope
import RunNoriRecover

/-! A finite inequality valid for every upper cutoff covering the observed widths. -/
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

def covered (S : Finset ℕ) (q : ℕ → ℕ) (X J : ℕ) (α : ℝ) :=
  ∀ i ∈ S, X*rad i (q i) ≤ α*J

theorem integrated (hr : RealWeil) (g : 0 < G) (a : 1 < α) (b : 1 < B) (y : B ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (q : ℕ → ℕ), shell X G q S →
      ∀ J : ℕ, 0 < J → J ≤ X → covered S q X J α →
        ∑ i ∈ S, energy i (q i) ≤ α/2*bill B C X J + α*G := by
  obtain ⟨C,c,e⟩ := summed hr g a b y
  have v := zero_lt_one.trans a
  refine ⟨C,c,?_⟩
  filter_upwards [e,eventually_gt_atTop 0] with X z p S q f J t j k
  have d : (∑ i ∈ S, ∑ r ∈ Icc 1 J, due X r α i (q i)) ≤ bill B C X J := by
    rw [sum_comm]
    refine le_trans ?_ (telescope (zero_lt_one.trans b) c t j)
    exact sum_le_sum fun r l => z S q f r (mem_Icc.mp l).1 ((mem_Icc.mp l).2.trans j)
  have h (i) (l : i ∈ S) := recover p v (f.1 i l).1 (f.1 i l).2.1 (f.1 i l).2.2.1 (k i l)
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left d (by positivity))
    (mul_le_mul_of_nonneg_left (volume_bound p g f) v.le)

#print axioms integrated
end LocalLegendre.RunNori
