import OMAReductions.R_oeis_a111213_R2_H1_R1
import Mathlib

-- Credit: @CherryRum
/-
# Counting empty square intervals using consecutive prime gaps

An empty interval starting at k^2, k at least r, supplies a block of 2r
integer points lying in one prime gap of length at least 2r. The blocks
are disjoint even if the corresponding prime gaps coincide. Charging the
points, rather than the number of intervals per gap, avoids double counting.
The consecutive-prime selection lemma is adapted from the author's
P-0117 development in CherryRum/math-results.
-/

namespace EmptySquareCount

open Finset
open scoped Classical

private noncomputable def nthP (i : ℕ) := Nat.nth Nat.Prime i
private noncomputable def gap (i : ℕ) := nthP (i+1) - nthP i

private theorem between {x : ℕ} (hx : 2 ≤ x) :
    ∃ i < x, nthP i ≤ x ∧ x < nthP (i+1) := by
  have h0 : nthP 0 = 2 := Nat.nth_prime_zero_eq_two
  have more (i : ℕ) : i < nthP i :=
    lt_of_lt_of_le (by omega : i < i + 2) (Nat.add_two_le_nth_prime i)
  have h : ∃ j, x < nthP j := ⟨x, more x⟩
  have hj := Nat.find_spec h
  have hjx := Nat.find_min' h (more x)
  have hpos : Nat.find h ≠ 0 := by
    intro he
    rw [he, h0] at hj
    omega
  have hp := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  refine ⟨Nat.find h - 1, by omega, le_of_not_gt hp, ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]


private noncomputable def long (r i : ℕ) : Finset ℕ :=
  if 2 * r ≤ gap i then Ico (nthP i) (nthP (i + 1)) else ∅

private theorem charge (B r : ℕ) :
    ((range B).biUnion (long r)).card * (2 * r) ≤ ∑ i ∈ range B, (gap i) ^ 2 := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  unfold long
  split_ifs with h
  · rw [Nat.card_Ico, ← gap, sq]
    exact Nat.mul_le_mul_left _ h
  · simp

private theorem blocks {k r : ℕ} (h : r ≤ k) :
    k ^ 2 + 2 * r < (k + 1) ^ 2 := by nlinarith

set_option maxHeartbeats 700000 in
theorem finite_bound (N r : ℕ) (hr : 2 ≤ r) :
    ((range (N + 1)).filter (fun k : ℕ =>
      ¬ ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2)).card * (2 * r) ^ 2 ≤
    r * (2 * r) ^ 2 + ∑ i ∈ range (N ^ 2), (gap i) ^ 2 := by
  let bad := (range (N + 1)).filter (fun k : ℕ =>
    ¬ ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2)
  let high := bad.filter (fun k => r ≤ k)
  let block := fun k : ℕ => Ico (k ^ 2) (k ^ 2 + 2 * r)
  have sep : (↑high : Set ℕ).PairwiseDisjoint block := by
    intro i hi j hj hij
    have hir : r ≤ i := (mem_filter.mp hi).2
    have hjr : r ≤ j := (mem_filter.mp hj).2
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    obtain ⟨hxi, hix⟩ := mem_Ico.mp hx
    obtain ⟨hxj, hjx⟩ := mem_Ico.mp hy
    rcases lt_or_gt_of_ne hij with lt | gt
    · exact (not_lt.mpr hxj) ((hix.trans (blocks hir)).trans_le
        (Nat.pow_le_pow_left (show i + 1 ≤ j by omega) 2))
    · exact (not_lt.mpr hxi) ((hjx.trans (blocks hjr)).trans_le
        (Nat.pow_le_pow_left (show j + 1 ≤ i by omega) 2))
  have size : (high.biUnion block).card = high.card * (2 * r) := by
    rw [card_biUnion sep]
    simp [block, Nat.card_Ico]
  have sub : high.biUnion block ⊆ (range (N ^ 2)).biUnion (long r) := by
    intro x hx
    obtain ⟨k, hk, hx⟩ := mem_biUnion.mp hx
    obtain ⟨hk', hkr⟩ := mem_filter.mp hk
    obtain ⟨hkn, empty⟩ := mem_filter.mp hk'
    have hn : k ≤ N := Nat.le_of_lt_succ (mem_range.mp hkn)
    obtain ⟨i, hi, left, right⟩ := between (x := k ^ 2) (by nlinarith)
    have upper : (k+1)^2 ≤ nthP (i+1) := by
      by_contra! h
      exact empty ⟨nthP (i+1), Nat.prime_nth_prime _, right, h⟩
    have end_le := (blocks hkr).le.trans upper
    have large : 2 * r ≤ gap i := by unfold gap; omega
    refine mem_biUnion.mpr ⟨i, mem_range.mpr (hi.trans_le (Nat.pow_le_pow_left hn 2)), ?_⟩
    rw [long, if_pos large]
    obtain ⟨l,u⟩ := mem_Ico.mp hx
    exact mem_Ico.mpr ⟨left.trans l, u.trans_le end_le⟩
  have big : high.card * (2 * r) ^ 2 ≤ ∑ i ∈ range (N ^ 2), (gap i) ^ 2 := by
    rw [sq, ← mul_assoc, ← size]
    exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (charge _ _)
  have cover : bad ⊆ range r ∪ high := by
    intro k hk
    rcases lt_or_ge k r with lt | ge
    · exact mem_union_left _ (mem_range.mpr lt)
    · exact mem_union_right _ (mem_filter.mpr ⟨hk, ge⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at count
  exact (Nat.mul_le_mul_right _ count).trans (by rw [add_mul]; exact Nat.add_le_add_left big _)

end EmptySquareCount

theorem OMA.solution : OMA.R_oeis_a111213_R2_H1_R1.H1 := by
  intro N r hr
  exact EmptySquareCount.finite_bound N r hr
