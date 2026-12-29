import Conjectures.Goldbach.LocalLegendreRunQuarterPower
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil

/-! Bound the weighted harmonic sum by injecting a frequency into its gcd and reduced index. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunShiftGrid
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

theorem harmonic_estimate (q : ℕ) :
    ∑ k ∈ Ico 1 q, ((k:ℝ)⁻¹ * q.gcd k) ≤ q.divisors.card * (1+log q) := by
  let f := fun k => (q.gcd k,k/(q.gcd k))
  let S := q.divisors ×ˢ Ico 1 q
  have h (k : ℕ) (t : k ∈ Ico 1 q) : 1 ≤ q.gcd k ∧ (q.gcd k)*(k/q.gcd k) = k :=
    ⟨Nat.gcd_pos_of_pos_right _ (mem_Ico.mp t).1,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)⟩
  have v (k : ℕ) (t : k ∈ Ico 1 q) : f k ∈ S := by
    obtain ⟨p,r⟩ := mem_Ico.mp t
    obtain ⟨g,d⟩ := h k t
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,by omega⟩,mem_Ico.mpr ⟨?_,?_⟩⟩
    · exact Nat.div_pos (Nat.le_of_dvd p (Nat.gcd_dvd_right ..)) g
    · exact (Nat.div_le_self ..).trans_lt r
  have i : Set.InjOn f (Ico 1 q : Finset ℕ) := by
    intro k a l b r
    rw [←(h k a).2,←(h l b).2]
    exact congrArg (fun e => e.1*e.2) r
  calc
    _ = ∑ e ∈ (Ico 1 q).image f, (e.2:ℝ)⁻¹ := by
      rw [sum_image i]
      apply sum_congr rfl
      intro k t
      obtain ⟨g,d⟩ := h k t
      have z : (q.gcd k:ℝ) ≠ 0 := by exact_mod_cast (show q.gcd k ≠ 0 by omega)
      have e : (q.gcd k:ℝ)*((k/q.gcd k:ℕ):ℝ) = k := by exact_mod_cast d
      change (k:ℝ)⁻¹ * q.gcd k = ((k/q.gcd k:ℕ):ℝ)⁻¹
      conv_lhs => rw [←e,mul_inv_rev, mul_assoc,inv_mul_cancel₀ z,mul_one]
    _ ≤ ∑ e ∈ S, (e.2:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr v) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      unfold S
      rw [sum_product]
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (harmonic_le_one_add_log q)
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast]
      exact sum_le_sum_of_subset_of_nonneg
        (fun k e => mem_Icc.mpr ⟨(mem_Ico.mp e).1,(mem_Ico.mp e).2.le⟩) (fun _ _ _ => by positivity)

#print axioms harmonic_estimate
end LocalLegendre.RunShiftGrid
