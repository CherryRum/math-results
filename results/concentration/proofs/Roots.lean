import Greedy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Finite collision exponents. Here r n will be 2 divided by the n-th
odd prime. The hypotheses on the total and on each tail are explicit. -/
namespace Peak
open Finset

theorem power_continuous {r : ℝ} (pos : 0 < r) : Continuous (fun t : ℝ => r ^ t) := by
  simp_rw [Real.rpow_def_of_pos pos]
  exact (continuous_const.mul continuous_id).rexp

theorem roots_below (r : ℕ → ℝ) {b k total : ℝ} (hb : b < 1)
    (pos : ∀ n, 0 < r n) (bound : ∀ n, r n ≤ b)
    (h : HasSum (fun n => r n ^ k) total) (hu : 1 ≤ total)
    (no_gap : ∀ n, r n ^ k ≤ total - ∑ j ∈ range (n+1), r j ^ k)
    {u : ℝ} (hu' : u < k) :
    ∃ s : Finset ℕ, ∃ t ∈ Set.Ioo u k, ∑ n ∈ s, r n ^ t = 1 := by
  have hp := (pos 0).trans_le (bound 0)
  have ld : 0 < k-u := sub_pos.mpr hu'
  have hδ := sub_pos.mpr (Real.rpow_lt_one hp.le hb ld)
  obtain ⟨s,hs,ht⟩ := strict_approx h (by norm_num) hu no_gap _ hδ
  let f := fun t : ℝ => ∑ n ∈ s, r n ^ t
  have c : Continuous f := continuous_finsetSum s (fun i _ => power_continuous (pos i))
  have bot : 1 < f u := by
    apply lt_of_mul_lt_mul_right _ (Real.rpow_pos_of_pos hp (k-u)).le
    rw [one_mul]
    calc
      _ < f k := by dsimp [f]; linarith
      _ ≤ f u * b ^ (k-u) := by
        dsimp [f]
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        calc
          _ = r i ^ u * r i ^ (k-u) := by rw [← Real.rpow_add (pos i),add_sub_cancel]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pos i).le (bound i) ld.le)
            (Real.rpow_pos_of_pos (pos i) u).le
  obtain ⟨t,tin,te⟩ := intermediate_value_Ioo' hu'.le c.continuousOn (show 1 ∈ Set.Ioo (f k) (f u)
    from ⟨ht,bot⟩)
  exact ⟨s,t,tin,te⟩

theorem collision_35 : ∃ t ∈ Set.Ioo (1:ℝ) 2,
    (2/3:ℝ)^t + (2/5:ℝ)^t = 1 := by
  have h : Continuous (fun t : ℝ => (2/3:ℝ)^t + (2/5:ℝ)^t) :=
    (power_continuous (by norm_num : (0:ℝ)<2/3)).add (power_continuous (by norm_num))
  exact intermediate_value_Ioo' (by norm_num : (1:ℝ) ≤ 2) h.continuousOn
    (show (1:ℝ) ∈ Set.Ioo ((2/3:ℝ)^(2:ℝ)+(2/5:ℝ)^(2:ℝ)) ((2/3:ℝ)^(1:ℝ)+(2/5:ℝ)^(1:ℝ))
      by constructor <;> norm_num [Real.rpow_two])

#print axioms roots_below
#print axioms collision_35
end Peak
