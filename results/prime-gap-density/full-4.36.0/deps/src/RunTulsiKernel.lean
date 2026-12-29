import RunClovePhysical

/-! Unit mass convolutions with unequal radii. Only the diagonal requires the two radii to match. -/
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

def kernel := freq (Fourier.smooth φ (ψ.normed volume))

theorem smooth_test : Test (kernel φ ψ) :=
  ⟨Complex.ofRealCLM.contDiff.comp (Fourier.smooth_diff φ ψ.continuous_normed),
    (Fourier.smooth_compact φ ψ.hasCompactSupport_normed).comp_left
      (g:=Complex.ofReal) Complex.ofReal_zero⟩

theorem kernel_nonneg (x : ℝ) : 0 ≤ (kernel φ ψ x).re := by
  change 0 ≤ ∫ y, φ.normed volume y * ψ.normed volume (x-y)
  exact integral_nonneg fun _ => mul_nonneg (φ.nonneg_normed _) (ψ.nonneg_normed _)

theorem kernel_norm (x : ℝ) : ‖kernel φ ψ x‖ = (kernel φ ψ x).re := by
  have e : kernel φ ψ x = ↑(kernel φ ψ x).re := rfl
  exact (congrArg norm e).trans (by rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (kernel_nonneg φ ψ _)])

theorem mass : L1 (kernel φ ψ) = 1 := by
  unfold L1
  simp only [kernel_norm]
  exact (Fourier.smooth_value φ ψ.integrable_normed).trans ψ.integral_normed

theorem bounded (x : ℝ) : (kernel φ ψ x).re ≤ 1/(2*ψ.rIn) := by
  have v (y : ℝ) : ψ.normed volume y ≤ 1 / (2*ψ.rIn) := by
    simpa only [Real.volume_real_closedBall ψ.rIn_pos.le] using
      ψ.normed_le_div_measure_closedBall_rIn volume y
  have g : Integrable (fun y : ℝ => φ.normed volume y * (1 / (2*ψ.rIn))) :=
    φ.integrable_normed.mul_const _
  have h : Integrable (fun y : ℝ => φ.normed volume y * ψ.normed volume (x-y)) :=
    (φ.continuous_normed.mul (ψ.continuous_normed.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  change (∫ y, φ.normed volume y * ψ.normed volume (x-y)) ≤ _
  refine (integral_mono h g (fun y => mul_le_mul_of_nonneg_left (v _) (φ.nonneg_normed _))).trans_eq ?_
  rw [integral_mul_const,φ.integral_normed,one_mul]

theorem endpt {u : ℝ} (h : φ.rOut+ψ.rOut ≤ |u|) : kernel φ ψ u = 0 := by
  have z (y : ℝ) (hy : ψ.rOut ≤ |y|) : ψ.normed volume y = 0 := by
    by_contra hn
    have he : y ∈ Function.support (ψ.normed volume) := hn
    rw [ψ.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at he
    exact he.not_ge hy
  have l : Fourier.smooth φ (ψ.normed volume) u = ψ.normed volume u := by
    apply φ.normed_convolution_eq_right
    intro y hy
    rw [Metric.mem_ball,Real.dist_eq] at hy
    have r := abs_sub_abs_le_abs_sub u y
    rw [abs_sub_comm] at r
    rw [z y (by linarith),z u (by linarith [φ.rOut_pos])]
  rw [kernel,freq,l,z u (by linarith [φ.rOut_pos]),Complex.ofReal_zero]

def ampAt (t : ℝ) := (transform (freq (φ.normed volume)) t).re

theorem amplitude (t : ℝ) : transform (freq (φ.normed volume)) t = ↑(ampAt φ t) := by
  rw [ampAt,Fourier.ft_rescale]
  have g := Fourier.conj_ft_even (f:=φ.normed volume) (fun y => φ.normed_neg y) (t/(2*π))
  have y := congrArg Complex.im g
  rw [Complex.conj_im] at y
  exact Complex.ext rfl (by rw [Complex.ofReal_im];linarith)

theorem product (t : ℝ) : transform (kernel φ ψ) t = ↑(ampAt φ t*ampAt ψ t) := by
  rw [kernel,Fourier.ft_rescale,Fourier.smooth_ft φ ψ.integrable_normed,
    ← Fourier.ft_rescale,← Fourier.ft_rescale,amplitude,amplitude,Complex.ofReal_mul]

#print axioms smooth_test
#print axioms kernel_nonneg
#print axioms kernel_norm
#print axioms mass
#print axioms bounded
#print axioms endpt
#print axioms amplitude
#print axioms product
end LocalLegendre.RunTulsi
