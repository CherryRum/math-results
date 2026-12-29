import Conjectures.Goldbach.LocalLegendreSplitLineBands

/-! A compactly supported Fourier transform from the overlap of a bump with its translate. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
open LocalLegendre.Spectral
namespace LocalLegendre.SplitLine
set_option maxHeartbeats 1100000

open FourierTransform
open scoped SchwartzMap InnerProductSpace FourierTransform

def rotate (w u : ℝ) := Complex.exp ((w*u:ℝ) * Complex.I)

theorem norm_rotate (w u : ℝ) : ‖rotate w u‖ = 1 := by
  simp [rotate,Complex.norm_exp]

theorem transfer {K : ℝ → ℝ} (h : Integrable K) (w : ℝ) :
    Integrable (fun u => (K u:ℂ)*rotate w u) := by
  apply h.norm.mono' ?_ (ae_of_all _ fun u => ?_)
  · exact h.ofReal.aestronglyMeasurable.mul (by unfold rotate; fun_prop)
  · simp [norm_rotate]

theorem translate (f : ℝ → ℂ) (a : ℝ) (u : ℝ) :
    𝓕 (fun x => f (x+a)) u = rotate (2*π*a) u * 𝓕 f u := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,← integral_const_mul]
  rw [←integral_add_right_eq_self
    (fun v : ℝ => rotate (2*π*a) u * (Complex.exp (↑(-2*π*v*u) * Complex.I) • f v)) a]
  apply integral_congr_ae
  filter_upwards with v
  simp only [smul_eq_mul,rotate,←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem compact_spectrum (f : 𝓢(ℝ,ℂ)) (hf : HasCompactSupport f) :
    ∃ L : ℝ, 0 < L ∧ ∀ w : ℝ, L < |w| →
      ∫ u : ℝ, ((‖𝓕 f u‖^2:ℝ):ℂ)*rotate w u = 0 := by
  obtain ⟨M,b⟩ := hf.isCompact.isBounded.exists_norm_le
  have bound (x : ℝ) (h : f x ≠ 0) : |x| ≤ M := b x (subset_tsupport _ h)
  refine ⟨2*π*(2*|M|+1),by positivity,?_⟩
  intro w hw
  let a := w/(2*π)
  have ha : 2*M < |a| := by
    unfold a
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*π),lt_div_iff₀ (by positivity)]
    linarith [Real.pi_pos,mul_le_mul_of_nonneg_left (le_abs_self M) Real.pi_pos.le]
  have hc : HasCompactSupport (fun x => f (x+a)) := hf.comp_homeomorph (Homeomorph.addRight a)
  let g := hc.toSchwartzMap ((f.smooth ⊤).comp (contDiff_id.add contDiff_const))
  have p (x : ℝ) : inner ℂ (f x) (g x) = 0 := by
    change inner ℂ (f x) (f (x+a)) = 0
    by_cases h : f x = 0
    · simp [h]
    by_cases k : f (x+a) = 0
    · simp [k]
    have l := abs_sub (x+a) x
    rw [add_sub_cancel_left] at l
    linarith [bound x h,bound (x+a) k]
  have r := SchwartzMap.integral_inner_fourier_fourier f g
  simp_rw [p,integral_zero] at r
  apply Eq.trans _ r
  apply integral_congr_ae
  filter_upwards with u
  have eq : 𝓕 g u = rotate w u * 𝓕 f u := by
    change 𝓕 (fun x => f (x+a)) u = _
    rw [translate,show 2*π*a=w by unfold a; field_simp]
    rfl
  rw [eq,RCLike.inner_apply,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm]

theorem moment (f : 𝓢(ℝ,ℂ)) (k : ℕ) : Integrable (fun u : ℝ => ‖u‖^k * ‖f u‖^2) := by
  apply ((f.integrable_pow_mul volume k).mul_const (SchwartzMap.seminorm ℝ 0 0 f)).mono' ?_
    (ae_of_all _ fun u => ?_)
  · fun_prop
  · rw [Real.norm_of_nonneg (by positivity),sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (f.norm_le_seminorm ℝ u)
      (norm_nonneg _)) (by positivity)

#print axioms compact_spectrum
#print axioms moment
end LocalLegendre.SplitLine
