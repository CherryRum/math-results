import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R2
import Mathlib

-- Credit: @CherryRum
/-
A fractional certificate for Hall's inequalities.

Share each column's unit weight equally among the incident rows in T.
For S contained in T, its combined weight cannot exceed the number of
columns meeting S. Its total shortfall is at most that of T. Strict
shortfall below one suffices because the two cardinalities are integers.
-/

open Finset

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R2.H1 := by
  intro k A T
  let d (p : ℕ) := (T.filter fun j => p ∈ A j).card
  let w (i : Fin k) := ∑ p ∈ A i, (d p : ℚ)⁻¹
  let loss (i : Fin k) := max (1 - w i) 0
  change (∑ i ∈ T, loss i) < 1 → ∀ S ⊆ T, S.card ≤ (S.biUnion A).card
  intro h S sub
  let U := S.biUnion A
  have expand : ∀ i ∈ S, w i =
      ∑ p ∈ U, if p ∈ A i then (d p : ℚ)⁻¹ else 0 := by
    intro i hi
    rw [← sum_filter]
    have e : U.filter (fun p => p ∈ A i) = A i := by
      ext p
      exact mem_filter.trans ⟨fun v => v.2, fun hp => ⟨mem_biUnion.mpr ⟨i,hi,hp⟩,hp⟩⟩
    rw [e]
  have cost : ∀ p ∈ U,
      (∑ i ∈ S, if p ∈ A i then (d p : ℚ)⁻¹ else 0) ≤ 1 := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
    have pos : 0 < d p := card_pos.mpr ⟨i,mem_filter.mpr ⟨sub hi,hpi⟩⟩
    have le : (S.filter fun j => p ∈ A j).card ≤ d p :=
      card_le_card (filter_subset_filter _ sub)
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact (div_le_one (by exact_mod_cast pos)).mpr (by exact_mod_cast le)
  have paid : (∑ i ∈ S, w i) ≤ (U.card : ℚ) := calc
    _ = ∑ p ∈ U, ∑ i ∈ S, if p ∈ A i then (d p : ℚ)⁻¹ else 0 := by
      rw [sum_congr rfl expand, sum_comm]
    _ ≤ ∑ _p ∈ U, (1 : ℚ) := sum_le_sum cost
    _ = _ := by simp
  have lost : (∑ i ∈ S, loss i) < 1 :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => le_max_right (1 - w i) 0)) h
  have hc : (S.card : ℚ) < U.card + 1 := calc
    _ = ∑ _i ∈ S, (1 : ℚ) := by simp
    _ ≤ ∑ i ∈ S, (w i + loss i) := by
      apply sum_le_sum
      intro i _
      unfold loss
      linarith only [le_max_left (1 - w i) 0]
    _ = (∑ i ∈ S, w i) + ∑ i ∈ S, loss i := sum_add_distrib
    _ < _ := add_lt_add_of_le_of_lt paid lost
  exact Nat.le_of_lt_succ (by exact_mod_cast hc)
