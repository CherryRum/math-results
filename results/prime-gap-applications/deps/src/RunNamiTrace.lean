import RunNamiPhysical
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

theorem compare (p : 8 ≤ N) (l : N ≤ r) (j : r < 2*N)
    (a : φ.rOut+φ.rOut ≤ pad N) (b : localAt N r u) :
    |RunKaze.smooth (atoms N) angle wt (shape φ) u-r| ≤ |readout (kernel φ φ) u|+6 := by
  have h : Test (sample φ u) := (smooth_test φ φ).shift _
  have y : Away (sample φ u) 1 :=
    fun v l' => Classical.byContradiction fun e => (bounds φ p l j a b e).1.not_ge l'.le
  have m := (Complex.abs_re_le_norm _).trans (coarse_tail h y)
  rw [show L1 (sample φ u) = 1 by rw [sample,L1_shift,RunTulsi.mass]] at m
  rw [← arithmetic φ p l j a b]
  change _ ≤ |(weilRHS (sample φ u)).re|+6
  rw [formula h le_rfl y gammaControl gammaSeries,Complex.sub_re,Complex.sub_re]
  obtain ⟨i,k⟩ := abs_le.mp (poles φ p l j a b)
  obtain ⟨z,w⟩ := abs_le.mp m
  rw [abs_le]
  constructor <;> linarith only [i,k,z,w,le_abs_self
    ((mainTerm (sample φ u)).re - (primeSum (sample φ u)).re - (tail (sample φ u)).re),
    neg_le_abs ((mainTerm (sample φ u)).re - (primeSum (sample φ u)).re - (tail (sample φ u)).re)]

theorem square {a b : ℝ} (e : |a| ≤ |b|+6) (z : ℝ) :
    (z*|a|)^2 ≤ 2*(z*b)^2+72*z^2 := by
  have l := pow_le_pow_left₀ (abs_nonneg a) e 2
  have v : |a|^2 ≤ 2*b^2+72 := by
    nlinarith only [l,sq_nonneg (|b|-6),sq_abs b]
  linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg z)]

#print axioms compare
#print axioms square
end LocalLegendre.RunNami
