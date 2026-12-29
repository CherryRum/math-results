import Batteries.Tactic.OpenPrivate
import Conjectures.Goldbach.LocalLegendreSpectralVariation

/-! Use the Gaussian estimate from SpectralKernel also for the primitive above the split height. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
open LocalLegendre.Spectral
namespace LocalLegendre.SplitLine
set_option maxHeartbeats 1100000

open private A rows full_bound from Conjectures.Goldbach.LocalLegendreSpectralKernel

theorem general_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 2 ≤ T →
    ∀ S : Finset ℂ, S ⊆ nontrivialZerosUpTo T →
    ∀ (a : ℂ → ℂ) (b : ℂ → ℝ), (∀ z ∈ S, ‖a z‖ = (zeroMultiplicity z:ℝ)*b z) →
    (∫ t in (0:ℝ)..2, ‖wave S a t‖^2) ≤ K*Real.log (T+2) *
      ∑ z ∈ S, (zeroMultiplicity z:ℝ)*b z^2 := by
  obtain ⟨C,hC,H⟩ := rows
  have hA : 0 ≤ A := norm_nonneg _
  refine ⟨Real.exp 4*((A*Real.exp 1*4+1)*C),by positivity,?_⟩
  intro T hT S incl a b eq
  let m (z : ℂ) := (zeroMultiplicity z:ℝ)
  let k (z w : ℂ) := (1+(z.im-w.im)^2)⁻¹
  let F (t : ℝ) := ‖wave S a t‖^2
  let G (t : ℝ) := Real.exp (-t^2)*F t
  have hc : Continuous F := (wave_cont S a).norm.pow 2
  obtain ⟨hi,hg⟩ := full_bound S a (fun z hz =>
    ⟨(mem_nontrivialZerosUpTo.mp (incl hz)).2.1,(mem_nontrivialZerosUpTo.mp (incl hz)).2.2.1⟩)
  change Integrable G at hi
  have hu : (∫ t in (0:ℝ)..2, F t) ≤ Real.exp 4*∫ t, G t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤2),←integral_const_mul]
    apply (setIntegral_mono_on (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((hi.const_mul _).integrableOn) measurableSet_Ioc ?_).trans
    · exact setIntegral_le_integral (hi.const_mul _) (ae_of_all _ fun t => by
        dsimp [G,F]; positivity)
    · intro t ht
      change F t ≤ Real.exp 4*(Real.exp (-t^2)*F t)
      rw [←mul_assoc,←Real.exp_add]
      exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr (by
        nlinarith [ht.1,ht.2]))
  have hs (z w : ℂ) : k z w = k w z := by
    dsimp only [k]
    rw [show w.im-z.im = -(z.im-w.im) by ring,even_two.neg_pow]
  have h := weighted_kernel_quadratic_le S m b k (fun _ _ => Nat.cast_nonneg _)
    (fun z _ w _ => inv_nonneg.mpr (by positivity)) (fun z _ w _ => hs z w)
  have hb : ∑ z ∈ S, m z*b z^2*(∑ w ∈ S,m w*k z w) ≤
      C*Real.log (T+2) * ∑ z ∈ S, m z*b z^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro z hz
    have hh : (∑ w ∈ S,m w*k z w) ≤ C*Real.log (T+2) := by
      apply le_trans _ (H hT z (incl hz))
      exact sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)
    apply (mul_le_mul_of_nonneg_left hh
      (mul_nonneg (show 0 ≤ m z from Nat.cast_nonneg _) (sq_nonneg (b z)))).trans_eq
    rw [mul_comm]
  have ha : (∑ z ∈ S, ∑ w ∈ S, ‖a z‖*‖a w‖*k z w) =
      ∑ z ∈ S, ∑ w ∈ S, (m z*b z)*(m w*b w)*k z w := by
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro w hw
    rw [eq z hz,eq w hw]
  have hp := hg.trans (mul_le_mul_of_nonneg_left (ha.le.trans (h.trans hb))
    (show 0 ≤ A * Real.exp 1 * 4 by positivity))
  apply hu.trans
  apply (mul_le_mul_of_nonneg_left hp (Real.exp_pos 4).le).trans
  rw [show Real.exp 4 * ((A * Real.exp 1 * 4 + 1) * C) * Real.log (T + 2) *
      (∑ z ∈ S, m z*b z^2) =
      Real.exp 4 * ((A * Real.exp 1 * 4 + 1) * (C*Real.log (T+2) *
      ∑ z ∈ S, m z*b z^2)) by ring]
  have hl := Real.log_nonneg (show 1 ≤ T+2 by linarith)
  dsimp only [m]
  gcongr
  linarith

#print axioms general_energy
end LocalLegendre.SplitLine
