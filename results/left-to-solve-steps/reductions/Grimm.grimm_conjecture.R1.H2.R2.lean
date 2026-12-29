import OMAReductions.R_Grimm_grimm_conjecture_R1
import Mathlib

-- Credit: @CherryRum
/-
# Grimm for runs of at least four composites via a fractional Hall bound

A round deletes each row having a prime factor private to that row.
After any number of rounds, divide a unit of weight for each remaining
prime equally over its incident rows. A row has shortfall max(1 - weight, 0).
H1 is a finite incidence inequality allowing the total shortfall to be
strictly less than one. H2 is a proposed sufficient number-theoretic
condition on the surviving rows and remains open here.

The key point of the reduction is that a smallest Hall obstruction would
survive every round. The bound in H1 then rules it out, even if some
surviving rows individually receive less than a unit.
-/

namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R2

open Finset

/-- A deficient family has a deficient subfamily with no private element. -/
private theorem repeated {k : ℕ} (A : Fin k → Finset ℕ)
    (bad : ∃ S : Finset (Fin k), (S.biUnion A).card < S.card) :
    ∃ S : Finset (Fin k), (S.biUnion A).card < S.card ∧
      ∀ i ∈ S, ∀ p ∈ A i, ∃ j ∈ S, j ≠ i ∧ p ∈ A j := by
  let B := (univ : Finset (Finset (Fin k))).filter fun S => (S.biUnion A).card < S.card
  obtain ⟨U, hU⟩ := bad
  obtain ⟨S, hS, hmin⟩ := exists_min_image B card ⟨U, mem_filter.mpr ⟨mem_univ _, hU⟩⟩
  have small := (mem_filter.mp hS).2
  refine ⟨S, small, ?_⟩
  intro i hi p hp
  have e := card_erase_of_mem hi
  have le : (S.erase i).card ≤ ((S.erase i).biUnion A).card := by
    by_contra! h
    have := hmin (S.erase i) (mem_filter.mpr ⟨mem_univ _, h⟩)
    omega
  have sub : (S.erase i).biUnion A ⊆ S.biUnion A := by
    intro q hq
    obtain ⟨j, hj, h⟩ := mem_biUnion.mp hq
    exact mem_biUnion.mpr ⟨j, (mem_erase.mp hj).2, h⟩
  have eq : (S.erase i).biUnion A = S.biUnion A :=
    eq_of_subset_of_card_le sub (by omega)
  have hmem : p ∈ (S.erase i).biUnion A := by
    rw [eq]
    exact mem_biUnion.mpr ⟨i, hi, hp⟩
  obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hmem
  exact ⟨j, (mem_erase.mp hj).2, (mem_erase.mp hj).1, hj'⟩

/-- Total positive shortfall below one suffices on any finite incidence family. -/
def H1 : Prop :=
  ∀ (k : ℕ) (A : Fin k → Finset ℕ) (T : Finset (Fin k)),
    let w := fun i : Fin k => ∑ p ∈ A i, (((T.filter fun j => p ∈ A j).card : ℚ)⁻¹)
    (∑ i ∈ T, max (1 - w i) 0) < 1 →
    ∀ S ⊆ T, S.card ≤ (S.biUnion A).card

/-- Proposed arithmetic input. This is sufficient and may be stronger than Grimm. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 4 ≤ k → (∀ i : Fin k, (n + i).Composite) →
    let A := fun i : Fin k => (n + i.val).primeFactors
    let peel := fun T : Finset (Fin k) =>
      T.filter fun i => ∀ p ∈ A i, ∃ j ∈ T, j ≠ i ∧ p ∈ A j
    ∃ r : ℕ, let T := peel^[r] univ
             let w := fun i : Fin k => ∑ p ∈ A i, (((T.filter fun j => p ∈ A j).card : ℚ)⁻¹)
             (∑ i ∈ T, max (1 - w i) 0) < 1

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R1.H2 := by
  intro bound input n k hn hk hc
  let A := fun i : Fin k => (n + i.val).primeFactors
  let peel := fun T : Finset (Fin k) =>
    T.filter fun i => ∀ p ∈ A i, ∃ j ∈ T, j ≠ i ∧ p ∈ A j
  obtain ⟨r, hr⟩ := input n k hn hk hc
  have hall : ∀ S : Finset (Fin k), S.card ≤ (S.biUnion A).card := by
    by_contra! h
    obtain ⟨S, hS, rep⟩ := repeated A h
    have alive : ∀ m : ℕ, S ⊆ peel^[m] univ := by
      intro m
      induction m with
      | zero => exact subset_univ _
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        intro i hi
        refine mem_filter.mpr ⟨ih hi, ?_⟩
        intro p hp
        obtain ⟨j, hj, ne, h⟩ := rep i hi p hp
        exact ⟨j, ih hj, ne, h⟩
    exact (not_lt.mpr (bound k A (peel^[r] univ) hr S (alive r))) hS
  obtain ⟨f, hf, hfA⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective A).mp hall
  refine ⟨⟨f, hf⟩, fun i => ?_⟩
  have h := Nat.mem_primeFactors.mp (hfA i)
  exact ⟨h.1, h.2.1⟩

end OMA.R_Grimm_grimm_conjecture_R1_H2_R2
