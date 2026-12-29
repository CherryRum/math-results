import AnalyticNumberTheory.DivisorProblems.DivisorCubeRoot

/-! Extension of the incomplete cube-root estimate of
AnalyticNumberTheory.DivisorProblems.DivisorCubeRoot (same Fourier cutoff).
Only the inverse-derivative term restricts the rightmost dyadic block.
Controlling it directly permits D^9 ≤ x^5. -/
noncomputable section
open Finset Real AnalyticNumberTheory AnalyticNumberTheory.DivisorProblems
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail.Panel

theorem sawtooth_wide {x y : ℝ} (hy : 1 ≤ y) (hyx : y ^ 3 = x)
    {D a b : ℕ} (hD : 0 < D) (hDa : D ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 * D) (rangeBound : (D : ℝ)^9 ≤ x^5) :
    |∑ n ∈ Ioc a b, AnalyticTools.Summation.sawtooth (x / n)| ≤ 700 * y := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hx : 0 < x := hyx ▸ pow_pos hy0 _
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hlen : (b : ℝ) - a ≤ D := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (by omega : b ≤ D + a)
  by_cases hsmall : (D : ℝ) ≤ y
  · calc _ ≤ ∑ _n ∈ Ioc a b, (1 / 2 : ℝ) :=
           (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => AnalyticTools.Summation.sawtooth_abs_le _)
         _ = ((b : ℝ) - a) * (1 / 2) := by simp [Nat.cast_sub hab]
         _ ≤ _ := by linarith only [hlen, hsmall, hy]
  let K := ⌈2 * (D : ℝ) / y⌉₊
  have hKlow : 2 * (D : ℝ) ≤ K * y := (div_le_iff₀ hy0).mp (Nat.le_ceil _)
  have hK : 2 ≤ K := by
    apply (Nat.add_one_le_ceil_iff (n := 1)).mpr
    rw [lt_div_iff₀ hy0]
    push_cast
    linarith
  have hKhigh : (K : ℝ) * y ≤ 3 * D := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (D : ℝ) / y)
    have hh := mul_lt_mul_of_pos_right hceil hy0
    rw [add_mul, div_mul_cancel₀ _ hy0.ne', one_mul] at hh
    change (⌈2 * (D : ℝ) / y⌉₊ : ℝ) * y ≤ 3 * D
    linarith
  let r := Real.sqrt (x / (4 * (D : ℝ) ^ 3))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrsq : r ^ 2 = x / (4 * (D : ℝ) ^ 3) := Real.sq_sqrt (by positivity)
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hfirst : ((b : ℝ) - a) * r * Real.sqrt K ≤ y := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen hr.le) (Real.sqrt_nonneg _))
    apply (sq_le_sq₀ (by positivity) hy0.le).mp
    rw [mul_pow, mul_pow, hrsq, Real.sq_sqrt hK0.le]
    have hKx : (K : ℝ) * x ≤ 3 * D * y ^ 2 := by
      rw [← hyx]
      calc (K : ℝ) * y ^ 3 = (K * y) * y ^ 2 := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hKhigh (sq_nonneg _)
    calc _ = K * x / (4 * D) := by field_simp
         _ ≤ y ^ 2 := by
           apply (div_le_iff₀ (by positivity : 0 < 4 * (D : ℝ))).2
           nlinarith only [hKx, mul_nonneg hD0.le (sq_nonneg y)]
  have hsecond : r⁻¹ ≤ 2 * y := by
    apply (sq_le_sq₀ (inv_nonneg.mpr hr.le) (by positivity)).mp
    rw [inv_pow, hrsq, inv_div]
    apply (div_le_iff₀ hx).mpr
    have cubed : ((D:ℝ)^3)^3 ≤ (x*y^2)^3 := by
      rw [←hyx] at rangeBound ⊢
      convert rangeBound using 1 <;> ring
    have lower := le_of_pow_le_pow_left₀ (by decide : 3≠0) (show 0≤x*y^2 by positivity) cubed
    nlinarith only [lower]
  have hfrac : ((b : ℝ) - a) / K ≤ y := (div_le_iff₀ hK0).mpr (by linarith only [hlen, hKlow, hD0])
  have hpi : 180 / (2 * Real.pi ^ 2) ≤ 10 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have hone : 1 / Real.pi ^ 2 + 1 / 2 ≤ 2 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (show 1 ≤ Real.pi ^ 2 by nlinarith [Real.pi_gt_three])
    linarith
  have hbound := abs_sum_reciprocal_sawtooth_le_sqrt_frequency hx hD hDa hab hb hK
  apply hbound.trans
  change _ + _ * (((b : ℝ) - a) * r * ((4 * Real.pi + 4) * Real.sqrt K) + r⁻¹ * (6 * Real.pi)) ≤ _
  rw [mul_comm (4 * Real.pi + 4) (Real.sqrt K), ← mul_assoc]
  have hlen0 : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  calc _ ≤ y * 2 + 10 * (y * 20 + (2 * y) * 24) := by
         gcongr <;> linarith only [Real.pi_lt_four]
       _ ≤ _ := by linarith only [hy]

#print axioms sawtooth_wide
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail.Panel
