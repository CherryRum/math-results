import Conjectures.Goldbach.LocalLegendreAmplifyIntegral
import Conjectures.Goldbach.LocalLegendreAmplifyValues

/-! Count the integral branch by its fourth moment instead of forcing it to be empty. Retain the total kernel mass in the mollifier factor. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunNarrow
set_option maxHeartbeats 2500000

open Complex (I)

theorem fourth :
    ∃ C > (0:ℝ), ∀ {T X : ℕ} {S : Finset ℂ} {K V : ℝ}, 1 ≤ T → 0 ≤ K → 0 ≤ V →
    (∀ z ∈ S,0 ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ j < 2*T+1, ((S.filter (fun z => ⌊z.im⌋₊=j)).card:ℝ) ≤ K) →
    (∀ z ∈ S,V ≤ ∫ v in -(4*(T:ℝ))..4*T, (1/(1+|v|)^4)*
        (‖riemannZeta ((1/2:ℂ)+((z.im+v:ℝ):ℂ)*I)‖*
          ‖dirichletPoly (fun n => (μ n:ℂ)) X ((1/2:ℂ)+((z.im+v:ℝ):ℂ)*I)‖)) →
    (S.card:ℝ)*V^4 ≤ C*K*T*(1+Real.log T)^4*(X:ℝ)^4 := by
  obtain ⟨D,hD,h₄⟩ := ingham_zeta_fourth_mean
  refine ⟨π^3*(2*π)*D,by positivity,?_⟩
  intro T X S K V hT hK hV him hcount hdet
  rcases S.eq_empty_or_nonempty with rfl|ne
  · rw [card_empty,Nat.cast_zero,zero_mul];positivity
  have R : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  let f (t : ℝ) := ‖riemannZeta ((1/2:ℂ)+t*I)‖
  let g (t : ℝ) := ‖dirichletPoly (fun n => (μ n:ℂ)) X ((1/2:ℂ)+t*I)‖
  let w (t : ℝ) := ∑ z ∈ S,1/(1+|t-z.im|)^4
  have hf : Continuous f := continuous_riemannZeta_half.norm
  have hg : Continuous g := by
    apply Continuous.norm
    apply (differentiable_rieszMobiusPolynomial X).continuous.comp
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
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
  have hw : Continuous w := by
    unfold w
    apply continuous_finsetSum
    intro z _
    exact continuous_const.div ((continuous_const.add (continuous_id.sub continuous_const).abs).pow 4)
      (fun v => by change (1+|v-z.im|)^4 ≠ 0; positivity)
  have nw (t : ℝ) : 0 ≤ w t := sum_nonneg fun _ _ => by positivity
  have hL : ∀ z ∈ S, 0 ≤ z.im ∧ z.im < (2*T+1:ℕ) := by
    intro z hz;obtain ⟨h₀,h₂⟩ := him z hz;exact ⟨h₀,by push_cast;linarith⟩
  let Y := 6*(T:ℝ)
  have t : -Y ≤ Y := neg_le_self (by unfold Y;positivity)
  have hd := ingham_sum_translated_detectors_le him hf hg (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hdet
  have hp := (pow_le_pow_left₀ (mul_nonneg R.le hV) hd 4).trans
    (weighted_interval_fourth_second t hw hf hg nw)
  have mw : (∫ x in -Y..Y,w x) ≤ π*S.card := ingham_kernel_integral_le S t
  have mf : (∫ x in -Y..Y,w x*(f x)^4) ≤ 2*π*K*(D*T*(1+log T)^4) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h₄ T hT) (by positivity : 0 ≤ 2*π*K))
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on t ((hw.mul (hf.pow 4)).intervalIntegrable ..)
      ((continuous_const.mul (hf.pow 4)).intervalIntegrable ..)
    exact fun x _ => mul_le_mul_of_nonneg_right (ingham_kernel_sum_le S hK hL hcount x) (show 0 ≤ (f x)^4 by positivity)
  have mg : (∫ x in -Y..Y,w x*(g x)^2) ≤ π*S.card*(X:ℝ)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right mw (sq_nonneg (X:ℝ)))
    rw [←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on t ((hw.mul (hg.pow 2)).intervalIntegrable ..)
      ((hw.mul continuous_const).intervalIntegrable ..)
    exact fun x _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg' x) 2) (nw x)
  have q := mul_le_mul mw mf (intervalIntegral.integral_nonneg t (fun x _ =>
    mul_nonneg (nw x) (by positivity))) (by positivity)
  have r := pow_le_pow_left₀ (intervalIntegral.integral_nonneg t (fun x _ =>
    mul_nonneg (nw x) (sq_nonneg (g x)))) mg 2
  have v := hp.trans (mul_le_mul q r (sq_nonneg _) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (S.card:ℝ)^3 by positivity)
  linarith only [v]

#print axioms fourth
end LocalLegendre.RunNarrow
