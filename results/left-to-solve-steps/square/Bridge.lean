import OMAReductions.R_oeis_a111213_R2_H1_R1
import Mathlib

/-! The fourth-logarithm gap bound used in the P-0117 archive would imply H2. -/

open Finset Filter Asymptotics Real

theorem eighthPowers_of_fourthLog
    (moment : (fun N : ℕ => ∑ i ∈ range N,
      ((Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i : ℕ) : ℝ)^2) =O[atTop]
        fun N : ℕ => (N : ℝ) * (Real.log N)^4) :
    OMA.R_oeis_a111213_R2_H1_R1.H2 := by
  have hp : Tendsto (fun t : ℕ => t ^ 8) atTop atTop :=
    tendsto_atTop_mono (f := fun t : ℕ => t)
      (fun t => Nat.le_self_pow (by decide) t) tendsto_id
  have small : (fun x : ℝ => (log x)^4) =o[atTop] fun x : ℝ => x := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      isLittleO_log_rpow_rpow_atTop (4:ℕ) (show (0:ℝ) < 1 by norm_num)
  have natlog : (fun t : ℕ => (log ((t^8:ℕ):ℝ))^4) =o[atTop] fun t : ℕ => (t:ℝ) := by
    have m := (small.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_left ((8:ℝ)^4)
    simpa only [Function.comp_def, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, mul_pow] using m
  have h := (isBigO_refl (fun t : ℕ => ((t^8:ℕ):ℝ)) atTop).mul_isLittleO natlog
  have r := (moment.comp_tendsto hp).trans_isLittleO h
  unfold OMA.R_oeis_a111213_R2_H1_R1.H2
  simpa only [Function.comp_def, Nat.cast_sum, Nat.cast_pow,
    show ∀ x : ℝ, x ^ 8 * x = x ^ 9 from fun x => by ring] using r

#print axioms eighthPowers_of_fourthLog
