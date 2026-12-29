/- Adapted from S. McColm (MIT-0) for Lean 4.36. See all-starts-source/README.md. -/
import Mathlib

open Asymptotics Filter MeasureTheory Topology
open Complex Finset
open scoped BigOperators Interval ContDiff

namespace RiemannZeta.GuthMaynard

theorem integral_abs_rpow_compl_Icc {a H : ℝ} (ha : a < -1) (hH : 0 < H) :
    ∫ u : ℝ in (Set.Icc (-H) H)ᶜ, |u| ^ a =
      -2 * H ^ (a + 1) / (a + 1) := by
  have hPosInt : IntegrableOn (fun u : ℝ => u ^ a) (Set.Ioi H) :=
    integrableOn_Ioi_rpow_of_lt ha hH
  have hNegInt : IntegrableOn (fun u : ℝ => |u| ^ a) (Set.Iio (-H)) := by
    have hPosInt' : IntegrableOn (fun u : ℝ => u ^ a) (Set.Ioi (-(-H))) := by
      simpa only [neg_neg] using hPosInt
    have h : IntegrableOn (fun u : ℝ => (-u) ^ a) (Set.Iio (-H)) := by
      exact hPosInt'.comp_neg_Iio (c := -H)
    apply h.congr_fun
    intro u hu
    change (-u) ^ a = |u| ^ a
    rw [abs_of_neg (lt_trans hu (neg_neg_of_pos hH))]
    simp
  have hPosAbs : IntegrableOn (fun u : ℝ => |u| ^ a) (Set.Ioi H) := by
    apply hPosInt.congr_fun
    intro u hu
    change u ^ a = |u| ^ a
    rw [abs_of_pos (hH.trans hu)]
    exact measurableSet_Ioi
  have hDisjoint : Disjoint (Set.Iio (-H)) (Set.Ioi H) := by
    rw [Set.disjoint_left]
    intro u huNeg huPos
    change u < -H at huNeg
    change H < u at huPos
    linarith
  have hCompl : (Set.Icc (-H) H)ᶜ = Set.Iio (-H) ∪ Set.Ioi H := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases hu : u < -H
      · exact Or.inl hu
      · exact Or.inr (lt_of_not_ge fun huH => h ⟨le_of_not_gt hu, huH⟩)
    · intro h hu
      rcases h with h | h <;> linarith
  rw [hCompl, setIntegral_union hDisjoint measurableSet_Ioi hNegInt hPosAbs]
  have hNegEq :
      ∫ u : ℝ in Set.Iio (-H), |u| ^ a = ∫ u : ℝ in Set.Ioi H, u ^ a := by
    rw [← integral_Iic_eq_integral_Iio]
    rw [← integral_comp_neg_Ioi H (fun u : ℝ => |u| ^ a)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change |-u| ^ a = u ^ a
    rw [abs_neg, abs_of_pos (hH.trans hu)]
  have hPosEq :
      ∫ u : ℝ in Set.Ioi H, |u| ^ a = ∫ u : ℝ in Set.Ioi H, u ^ a := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change |u| ^ a = u ^ a
    rw [abs_of_pos (hH.trans hu)]
  rw [hNegEq, hPosEq, integral_Ioi_rpow_of_lt ha hH]
  ring

theorem integrableOn_abs_rpow_compl_Icc {a H : ℝ} (ha : a < -1) (hH : 0 < H) :
    IntegrableOn (fun u : ℝ => |u| ^ a) (Set.Icc (-H) H)ᶜ := by
  have hPosInt : IntegrableOn (fun u : ℝ => u ^ a) (Set.Ioi H) :=
    integrableOn_Ioi_rpow_of_lt ha hH
  have hPosAbs : IntegrableOn (fun u : ℝ => |u| ^ a) (Set.Ioi H) := by
    apply hPosInt.congr_fun
    · intro u hu
      change u ^ a = |u| ^ a
      rw [abs_of_pos (hH.trans hu)]
    · exact measurableSet_Ioi
  have hNegAbs : IntegrableOn (fun u : ℝ => |u| ^ a) (Set.Iio (-H)) := by
    have hPosInt' : IntegrableOn (fun u : ℝ => u ^ a) (Set.Ioi (-(-H))) := by
      simpa only [neg_neg] using hPosInt
    have h : IntegrableOn (fun u : ℝ => (-u) ^ a) (Set.Iio (-H)) :=
      hPosInt'.comp_neg_Iio (c := -H)
    apply h.congr_fun
    intro u hu
    change (-u) ^ a = |u| ^ a
    rw [abs_of_neg (lt_trans hu (neg_neg_of_pos hH))]
    simp
  have hCompl : (Set.Icc (-H) H)ᶜ = Set.Iio (-H) ∪ Set.Ioi H := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases hu : u < -H
      · exact Or.inl hu
      · exact Or.inr (lt_of_not_ge fun huH => h ⟨le_of_not_gt hu, huH⟩)
    · intro h hu
      rcases h with h | h <;> linarith
  rw [hCompl]
  exact hNegAbs.union hPosAbs

theorem eventually_log_nat_power_le_rpow
    (B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, (Real.log T) ^ B ≤ T ^ η := by
  have hLittle := isLittleO_log_rpow_rpow_atTop (B : ℝ) hη
  filter_upwards [hLittle.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with T hBound hT
  have hLogNonneg : 0 ≤ Real.log T := Real.log_nonneg hT
  have hTNonneg : 0 ≤ T := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLogNonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hTNonneg _)] at hBound
  rw [← Real.rpow_natCast]
  exact hBound

theorem harmonic_le_epsilon_rpow
    {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ((harmonic L : ℚ) : ℝ) ≤
      (1 + ε⁻¹) * max 1 ((L : ℝ) ^ ε) := by
  by_cases hL : L = 0
  · simp [hL, add_nonneg zero_le_one (inv_nonneg.mpr hε.le)]
  have hLPos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hL
  have hpowOne : (1 : ℝ) ≤ (L : ℝ) ^ ε := by
    simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hLone hε.le
  have hlogPower := Real.log_le_sub_one_of_pos
    (Real.rpow_pos_of_pos hLPos ε)
  rw [Real.log_rpow hLPos] at hlogPower
  have hlog : Real.log L ≤ ε⁻¹ * ((L : ℝ) ^ ε - 1) := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hε).2 (by simpa [mul_comm] using hlogPower)
  calc
    ((harmonic L : ℚ) : ℝ) ≤ 1 + Real.log L := harmonic_le_one_add_log L
    _ ≤ 1 + ε⁻¹ * ((L : ℝ) ^ ε - 1) := by linarith
    _ ≤ (1 + ε⁻¹) * ((L : ℝ) ^ ε) := by
      have hinv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
      nlinarith
    _ ≤ (1 + ε⁻¹) * max 1 ((L : ℝ) ^ ε) := by
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

theorem setIntegral_le_integral_of_nonneg
    (g : ℝ → ℝ) (hg : Integrable g) (hgnonneg : ∀ x, 0 ≤ g x)
    (s : Set ℝ) :
    (∫ x in s, g x) ≤ ∫ x : ℝ, g x := by
  exact MeasureTheory.integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall hgnonneg) hg

noncomputable def dfiUnitRedundantBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

end RiemannZeta.GuthMaynard
