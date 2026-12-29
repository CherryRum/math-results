import PrimeGaps07998.PositiveKernel

/-! Autocorrelations of normalized bumps with arbitrary inner and outer radii. -/
noncomputable section
namespace LocalLegendre.RunThyme
open Finset Filter MeasureTheory PrimeGaps PrimeGaps.Fourier
open scoped Topology Classical ContDiff ComplexConjugate Real
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
variable (φ : ContDiffBump (0:ℝ))
variable {f : ℝ → ℝ} {S : Finset ℝ} {d a x : ℝ}

def bump := smooth φ (φ.normed volume)
def power (t : ℝ) := ‖ft (freq (φ.normed volume)) t‖^2

theorem bump_smooth : ContDiff ℝ ∞ (bump φ) :=
  smooth_diff φ φ.continuous_normed

theorem bump_compact : HasCompactSupport (bump φ) :=
  smooth_compact φ φ.hasCompactSupport_normed

theorem bump_area : (∫ u, bump φ u) = 1 :=
  (smooth_value φ φ.integrable_normed).trans φ.integral_normed

theorem bump_end {u : ℝ} (h : 2*φ.rOut ≤ |u|) : bump φ u = 0 := by
  have z (y : ℝ) (hy : φ.rOut ≤ |y|) : φ.normed volume y = 0 := by
    by_contra hn
    have he : y ∈ Function.support (φ.normed volume) := hn
    rw [φ.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at he
    exact he.not_ge hy
  have k : bump φ u = φ.normed volume u := by
    apply φ.normed_convolution_eq_right
    intro y hy
    rw [Metric.mem_ball,Real.dist_eq] at hy
    have r := abs_sub_abs_le_abs_sub u y
    rw [abs_sub_comm] at r
    rw [z y (by linarith),z u (by linarith [φ.rOut_pos])]
  exact k.trans (z u (by linarith [φ.rOut_pos]))

theorem bump_max (u : ℝ) : bump φ u ≤ 1 / (2*φ.rIn) := by
  have v (y : ℝ) : φ.normed volume y ≤ 1 / (2*φ.rIn) := by
    simpa only [Real.volume_real_closedBall φ.rIn_pos.le] using
      φ.normed_le_div_measure_closedBall_rIn volume y
  have g : Integrable (fun y : ℝ => φ.normed volume y * (1 / (2*φ.rIn))) :=
    φ.integrable_normed.mul_const _
  have h : Integrable (fun y : ℝ => φ.normed volume y * φ.normed volume (u-y)) :=
    (φ.continuous_normed.mul (φ.continuous_normed.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  change (∫ y, φ.normed volume y * φ.normed volume (u-y)) ≤ _
  refine (integral_mono h g (fun y => mul_le_mul_of_nonneg_left (v _) (φ.nonneg_normed _))).trans_eq ?_
  rw [integral_mul_const,φ.integral_normed,one_mul]

theorem bump_ft (t : ℝ) : ft (freq (bump φ)) t = ↑(power φ t) := by
  rw [bump,smooth_ft φ φ.integrable_normed]
  have he := conj_ft_even (f:=φ.normed volume) (fun y => φ.normed_neg y) t
  simpa only [he,Complex.normSq_eq_norm_sq,power] using
    (Complex.mul_conj (ft (freq (φ.normed volume)) t))

theorem integrable_transform (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (ft (freq f)) := by
  obtain ⟨g,hg⟩ := freq_schwartz hf hc
  exact hg ▸ g.integrable

theorem inverse_real (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ t, (ft (freq f) t).re) = f 0 := by
  have h := integrable_transform hf hc
  refine (integral_re h).trans ?_
  exact congrArg Complex.re (inversion_at_zero (Complex.continuous_ofReal.comp hf.continuous)
    (hf.continuous.integrable_of_hasCompactSupport hc).ofReal h)

#print axioms bump_smooth
#print axioms bump_compact
#print axioms bump_area
#print axioms bump_end
#print axioms bump_max
#print axioms bump_ft
#print axioms integrable_transform
#print axioms inverse_real
end LocalLegendre.RunThyme
