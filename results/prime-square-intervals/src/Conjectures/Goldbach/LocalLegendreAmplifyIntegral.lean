import Conjectures.Goldbach.LocalLegendreHybridSecond
import Conjectures.Goldbach.LocalLegendreSpectralBudget
import Conjectures.Goldbach.LocalLegendreAmplifyScale

/-! Control the Riesz integral pointwise throughout the chosen strip. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.Amplify
set_option maxHeartbeats 1300000

open Complex (I)

theorem integral_bound {T X : ℕ} {r F : ℝ} (t : 1 ≤ T)
    (r₁ : (T:ℝ) ≤ r) (r₂ : r ≤ 2*T) (f₀ : 0 < F)
    (weyl : ∀ u ∈ Set.Icc (-(6*(T:ℝ))) (6*T), ‖riemannZeta ((1/2:ℂ)+u*I)‖ ≤ F) :
    (∫ v in -(4*(T:ℝ))..4*T, (1/(1+|v|)^4)*
      (‖riemannZeta ((1/2:ℂ)+((r+v:ℝ):ℂ)*I)‖*
        ‖dirichletPoly (fun n => (μ n:ℂ)) X ((1/2:ℂ)+((r+v:ℝ):ℂ)*I)‖)) ≤ π*(F*X) := by
  let f (t : ℝ) := ‖riemannZeta ((1/2:ℂ)+t*I)‖
  let g (t : ℝ) := ‖dirichletPoly (fun n => (μ n:ℂ)) X ((1/2:ℂ)+t*I)‖
  have hf : Continuous f := AnalyticNumberTheory.RiemannZeta.continuous_riemannZeta_half.norm
  have hg : Continuous g := by
    apply Continuous.norm
    apply (AnalyticNumberTheory.RiemannZeta.differentiable_rieszMobiusPolynomial X).continuous.comp
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  let w (v : ℝ) := 1/(1+|v|)^4
  have hw : Continuous w := continuous_const.div ((continuous_const.add continuous_id.abs).pow 4)
    (fun v => by change (1+|v|)^4 ≠ 0; positivity)
  have hg' (u : ℝ) : g u ≤ X := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _n ∈ Icc 1 X, (1:ℝ) := by
        apply sum_le_sum
        intro n hn
        have hnr : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        rw [norm_mul,Complex.norm_natCast_cpow_of_pos (mem_Icc.mp hn).1]
        apply (mul_le_of_le_one_left (by positivity) (norm_moebius_complex_le n)).trans
        apply Real.rpow_le_one_of_one_le_of_nonpos hnr
        norm_num
      _ = _ := by simp
  have rt : (1:ℝ) ≤ T := by exact_mod_cast t
  have hab : -(4*(T:ℝ)) ≤ 4*T := by linarith
  have hπ : (∫ v in -(4*(T:ℝ))..4*T, w v) ≤ π := by
    simpa [w] using ingham_kernel_integral_le ({0} : Finset ℂ) hab
  have sf := hf.comp (continuous_const.add continuous_id : Continuous (fun x : ℝ => r+x))
  have sg := hg.comp (continuous_const.add continuous_id : Continuous (fun x : ℝ => r+x))
  calc
    _ ≤ ∫ v in -(4*(T:ℝ))..4*T, w v*(F*X) := by
      apply intervalIntegral.integral_mono_on hab ((hw.mul (sf.mul sg)).intervalIntegrable ..)
        ((hw.mul continuous_const).intervalIntegrable ..)
      intro v hv
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ w v by unfold w; positivity)
      exact mul_le_mul (weyl (r+v) ⟨by linarith [hv.1],by linarith [hv.2]⟩) (hg' (r+v))
        (Real.sqrt_nonneg _) f₀.le
    _ ≤ _ := by
      rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right hπ (by positivity)

#print axioms integral_bound
end LocalLegendre.Amplify
