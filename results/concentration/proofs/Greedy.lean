import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-! Approximating a prescribed level strictly from below.
At equality a term is skipped rather than taken. -/
namespace Peak
open Finset Filter

theorem strict_prefix {f : ℕ → ℝ} {total x : ℝ} (hx : 0 < x) (hu : x ≤ total)
    (no_gap : ∀ n, f n ≤ total - ∑ j ∈ range (n+1), f j)
    (n : ℕ) :
    ∃ s : Finset ℕ, s ⊆ range n ∧ 0 < x - ∑ j ∈ s, f j ∧
      x - ∑ j ∈ s, f j ≤ total - ∑ j ∈ range n, f j := by
  induction n with
  | zero => exact ⟨∅, empty_subset _, by simpa, by simpa⟩
  | succ n ih =>
    obtain ⟨s,hsub,lo,hi⟩ := ih
    have incl := hsub.trans (range_mono (Nat.le_succ n))
    by_cases t : f n < x - ∑ j ∈ s, f j
    · have absent : n ∉ s := fun h => (Nat.lt_irrefl n) (mem_range.mp (hsub h))
      refine ⟨insert n s,insert_subset (mem_range.mpr (Nat.lt_succ_self n)) incl,?_,?_⟩
      · rw [sum_insert absent]; linarith
      · rw [sum_insert absent,sum_range_succ]; linarith
    exact ⟨s,incl,lo,(le_of_not_gt t).trans (no_gap n)⟩

theorem strict_approx {f : ℕ → ℝ} {total x : ℝ} (h : HasSum f total)
    (hx : 0 < x) (hu : x ≤ total)
    (no_gap : ∀ n, f n ≤ total - ∑ j ∈ range (n+1), f j)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset ℕ, x-δ < ∑ j ∈ s, f j ∧ ∑ j ∈ s, f j < x := by
  have t := h.tendsto_sum_nat
  obtain ⟨n,hn⟩ := (t.eventually (lt_mem_nhds (show total-δ < total by linarith))).exists
  obtain ⟨s,_,u,v⟩ := strict_prefix hx hu no_gap n
  refine ⟨s,?_,by linarith⟩
  change total - δ < ∑ i ∈ range n, f i at hn
  linarith

#print axioms strict_approx
end Peak
