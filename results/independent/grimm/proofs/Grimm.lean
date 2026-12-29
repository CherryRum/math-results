import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Push

/-!
# Fractional certificates for Grimm's prime matchings

Yulin Liu, with assistance from OpenAI Codex.

Repeatedly remove all rows with a private prime factor. On the remaining
rows, split one unit of weight for each prime equally among its occurrences.
The sum of positive shortfalls from one can be strictly positive. It suffices
that it be less than one, since Hall's inequalities compare integers.

This file proves a sufficient condition and two explicit matching certificates.
It does not prove the sufficient condition for all composite runs.
-/

namespace MorePrimeProjects
open Finset
noncomputable section

def Matching (a k : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, Function.Injective f ∧ ∀ i, (f i).Prime ∧ f i ∣ a + i.val

def Grimm : Prop :=
  ∀ a k : ℕ, 2 ≤ a → 1 ≤ k → (∀ i : Fin k, ¬(a + i.val).Prime) → Matching a k

def factors (a : ℕ) {k : ℕ} (i : Fin k) := (a + i.val).primeFactors

theorem matching_iff_hall {a k : ℕ} (ha : 0 < a) :
    Matching a k ↔ ∀ s : Finset (Fin k), s.card ≤ (s.biUnion (factors a)).card := by
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  have nz : ∀ i : ℕ, a+i ≠ 0 := fun i => by omega
  constructor
  · rintro ⟨f, hi, h⟩
    exact ⟨f, hi, fun i => (Nat.mem_primeFactors_of_ne_zero (nz i.val)).mpr (h i)⟩
  · rintro ⟨f, hi, h⟩
    exact ⟨f, hi, fun i => (Nat.mem_primeFactors_of_ne_zero (nz i.val)).mp (h i)⟩

/-- 若无法匹配，存在一个恰好缺一个素因子的非空子集。
其中每个素因子至少出现两次，且可用所在位置到两端的距离约束。 -/
theorem obstruction {a k : ℕ} (ha : 0 < a) (bad : ¬ Matching a k) :
    ∃ s : Finset (Fin k), s.Nonempty ∧ (s.biUnion (factors a)).card + 1 = s.card ∧
      ∀ i ∈ s, ∀ q ∈ factors a i,
        (∃ j ∈ s, j ≠ i ∧ q ∈ factors a j) ∧ (q ≤ i.val ∨ i.val + q < k) := by
  rw [matching_iff_hall ha] at bad
  push Not at bad
  let B := (univ : Finset (Finset (Fin k))).filter
    (fun s => (s.biUnion (factors a)).card < s.card)
  obtain ⟨u,hu⟩ := bad
  obtain ⟨s,hs,minimal⟩ := exists_min_image B card ⟨u, mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have small := (mem_filter.mp hs).2
  have ne : s.Nonempty := card_pos.mp (by omega)
  have erase_eq : ∀ i ∈ s, (s.erase i).biUnion (factors a) = s.biUnion (factors a) ∧
      (s.biUnion (factors a)).card + 1 = s.card := by
    intro i hi
    have e := card_erase_of_mem hi
    have lower : (s.erase i).card ≤ ((s.erase i).biUnion (factors a)).card := by
      by_contra! h
      have v := minimal (s.erase i) (mem_filter.mpr ⟨mem_univ _,h⟩)
      omega
    have sub : (s.erase i).biUnion (factors a) ⊆ s.biUnion (factors a) := by
      intro q hq
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hq
      exact mem_biUnion.mpr ⟨j,(mem_erase.mp hj).2,h⟩
    have upper := card_le_card sub
    exact ⟨eq_of_subset_of_card_le sub (by omega), by omega⟩
  obtain ⟨x,hx⟩ := ne
  refine ⟨s,⟨x,hx⟩,(erase_eq x hx).2,?_⟩
  intro i hi q hq
  have hmem : q ∈ (s.erase i).biUnion (factors a) := by
    rw [(erase_eq i hi).1]
    exact mem_biUnion.mpr ⟨i,hi,hq⟩
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hmem
  obtain ⟨hne,hjs⟩ := mem_erase.mp hj
  refine ⟨⟨j,hjs,hne,hj'⟩,?_⟩
  have di := (Nat.mem_primeFactors.mp hq).2.1
  have dj := (Nat.mem_primeFactors.mp hj').2.1
  rcases lt_or_gt_of_ne hne with lt | gt
  · left
    have d := Nat.dvd_sub di dj
    have := Nat.le_of_dvd (by omega : 0 < a+i.val - (a+j.val)) d
    omega
  · right
    have d := Nat.dvd_sub dj di
    have := Nat.le_of_dvd (by omega : 0 < a+j.val - (a+i.val)) d
    omega

/-- 有限判据。对删去具有独占素因子的位置后留下的子集做检查。 -/
theorem matching_iff_repeated {a k : ℕ} (ha : 0 < a) :
    Matching a k ↔ ∀ s : Finset (Fin k), s.Nonempty →
      (∀ i ∈ s, ∀ q ∈ factors a i, ∃ j ∈ s, j ≠ i ∧ q ∈ factors a j) →
      s.card ≤ (s.biUnion (factors a)).card := by
  refine ⟨fun m s _ _ => (matching_iff_hall ha).mp m s, ?_⟩
  intro h
  by_contra bad
  obtain ⟨s,ne,eq,rep⟩ := obstruction ha bad
  have := h s ne fun i hi q hq => (rep i hi q hq).1
  omega

/-- 一轮删除有独占素因子的位置。 -/
def peel (a : ℕ) {k : ℕ} (t : Finset (Fin k)) : Finset (Fin k) :=
  t.filter fun i => ∀ q ∈ factors a i, ∃ j ∈ t, j ≠ i ∧ q ∈ factors a j

def degree (a : ℕ) {k : ℕ} (t : Finset (Fin k)) (q : ℕ) : ℕ :=
  (t.filter fun i => q ∈ factors a i).card

def weight (a : ℕ) {k : ℕ} (t : Finset (Fin k)) (i : Fin k) : ℚ :=
  ∑ q ∈ factors a i, (degree a t q : ℚ)⁻¹

/-- 每个素因子总共只分出一份。 -/
theorem weight_hall {a k : ℕ} {s t : Finset (Fin k)} (sub : s ⊆ t)
    (h : ∀ i ∈ s, 1 ≤ weight a t i) : s.card ≤ (s.biUnion (factors a)).card := by
  let u := s.biUnion (factors a)
  have expand : ∀ i ∈ s, weight a t i =
      ∑ q ∈ u, if q ∈ factors a i then (degree a t q : ℚ)⁻¹ else 0 := by
    intro i hi
    rw [← sum_filter]
    have e : u.filter (fun q => q ∈ factors a i) = factors a i := by
      ext q
      exact mem_filter.trans ⟨fun v => v.2, fun hq => ⟨mem_biUnion.mpr ⟨i,hi,hq⟩,hq⟩⟩
    rw [e, weight]
  have cost : ∀ q ∈ u,
      (∑ i ∈ s, if q ∈ factors a i then (degree a t q : ℚ)⁻¹ else 0) ≤ 1 := by
    intro q hq
    obtain ⟨i,hi,hqi⟩ := mem_biUnion.mp hq
    have pos : 0 < degree a t q := card_pos.mpr ⟨i,mem_filter.mpr ⟨sub hi,hqi⟩⟩
    have le : (s.filter fun j => q ∈ factors a j).card ≤ degree a t q :=
      card_le_card (filter_subset_filter _ sub)
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact (div_le_one (by exact_mod_cast pos)).mpr (by exact_mod_cast le)
  have hc : (s.card : ℚ) ≤ (u.card : ℚ) := calc
    _ = ∑ _i ∈ s, (1 : ℚ) := by simp
    _ ≤ ∑ i ∈ s, weight a t i := sum_le_sum h
    _ = ∑ q ∈ u, ∑ i ∈ s, if q ∈ factors a i then (degree a t q : ℚ)⁻¹ else 0 := by
      rw [sum_congr rfl expand, sum_comm]
    _ ≤ ∑ _q ∈ u, (1 : ℚ) := sum_le_sum cost
    _ = _ := by simp
  exact_mod_cast hc

/-- 任意轮数后，若剩余每个位置的权重至少为 1，则原区间存在匹配。 -/
theorem matching_of_peel_weight {a k : ℕ} (ha : 0 < a) (r : ℕ)
    (h : ∀ i ∈ (peel a)^[r] (univ : Finset (Fin k)),
      1 ≤ weight a ((peel a)^[r] univ) i) : Matching a k := by
  apply (matching_iff_repeated ha).mpr
  intro s _ rep
  have sub : ∀ n : ℕ, s ⊆ (peel a)^[n] (univ : Finset (Fin k)) := by
    intro n
    induction n with
    | zero => exact subset_univ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      refine mem_filter.mpr ⟨ih hi, ?_⟩
      intro q hq
      obtain ⟨j,hj,e,hf⟩ := rep i hi q hq
      exact ⟨j,ih hj,e,hf⟩
  exact weight_hall (sub r) (fun i hi => h i (sub r hi))


/-- The share of the incident columns assigned to row i of a finite incidence family. -/
def share {k : ℕ} (A : Fin k → Finset ℕ) (T : Finset (Fin k)) (i : Fin k) : ℚ :=
  ∑ p ∈ A i, (((T.filter fun j => p ∈ A j).card : ℚ)⁻¹)

/-- An integral Hall deficit would cost at least a unit of positive shortfall. -/
theorem fractional_hall (k : ℕ) (A : Fin k → Finset ℕ) (T : Finset (Fin k)) :
    (∑ i ∈ T, max (1 - share A T i) 0) < 1 →
    ∀ S ⊆ T, S.card ≤ (S.biUnion A).card := by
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

/-- The total shortfall is computed after any finite number of simultaneous
deletions. No upper bound on the starting integer or the run length is needed. -/
theorem matching_of_peel_shortfall {a k : ℕ} (ha : 0 < a) (r : ℕ)
    (h : (∑ i ∈ (peel a)^[r] (univ : Finset (Fin k)),
      max (1 - weight a ((peel a)^[r] univ) i) 0) < 1) : Matching a k := by
  apply (matching_iff_repeated ha).mpr
  intro s _ rep
  have sub : ∀ n : ℕ, s ⊆ (peel a)^[n] (univ : Finset (Fin k)) := by
    intro n
    induction n with
    | zero => exact subset_univ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      refine mem_filter.mpr ⟨ih hi, ?_⟩
      intro p hp
      obtain ⟨j, hj, ne, hjp⟩ := rep i hi p hp
      exact ⟨j, ih hj, ne, hjp⟩
  exact fractional_hall k (factors a) ((peel a)^[r] univ) h s (sub r)

/-- A sufficient condition on composite runs. The arithmetic hypothesis remains open here. -/
theorem grimm_of_shortfall (budget : ∀ a k : ℕ, 2 ≤ a → 1 ≤ k →
    (∀ i : Fin k, ¬(a + i.val).Prime) →
    ∃ r : ℕ, (∑ i ∈ (peel a)^[r] (univ : Finset (Fin k)),
        max (1 - weight a ((peel a)^[r] univ) i) 0) < 1) : Grimm := by
  intro a k ha hk hc
  obtain ⟨r, h⟩ := budget a k ha hk hc
  exact matching_of_peel_shortfall (by omega) r h

/-- Three abstract rows. One receives only half a unit, yet the shortfall
certificate succeeds. Every column is shared by exactly two rows. -/
theorem positive_shortfall_example :
    let A : Fin 3 → Finset ℕ := fun i =>
      if i = 0 then {2} else if i = 1 then {2,3,5} else {3,5}
    share A univ 0 = 1/2 ∧ (∑ i, max (1 - share A univ i) 0) = 1/2 := by
  decide +kernel

/-- At total shortfall exactly one, Hall's inequality can fail even for two rows. -/
theorem strict_threshold_example :
    let A : Fin 2 → Finset ℕ := fun _ => {2}
    (∑ i, max (1 - share A univ i) 0) = 1 ∧ (univ.biUnion A).card < (univ : Finset (Fin 2)).card := by
  decide +kernel

-- 两个具体区间的完整匹配证书。下面的证明不依赖实验脚本。
private def certA : List ℕ :=
  [131, 5, 263, 17, 11, 23, 53, 59, 19, 13, 3, 107, 67, 179, 269, 7, 2]

private def certB : List ℕ :=
  [367, 29, 839, 691, 89, 31, 47, 3917, 113, 23, 653, 2351, 2939, 3919, 5879, 1069,
   5, 19, 5881, 1307, 17, 13, 37, 41, 1471, 3923, 11, 79, 3, 61, 7, 157, 2]

set_option maxHeartbeats 800000 in
theorem interval524 : Matching 524 17 := by
  refine ⟨certA.get, List.nodup_iff_injective_get.mp (by decide : certA.Nodup), ?_⟩
  intro i
  fin_cases i
  · change Nat.Prime 131 ∧ 131 ∣ 524
    norm_num
  · change Nat.Prime 5 ∧ 5 ∣ 525
    norm_num
  · change Nat.Prime 263 ∧ 263 ∣ 526
    norm_num
  · change Nat.Prime 17 ∧ 17 ∣ 527
    norm_num
  · change Nat.Prime 11 ∧ 11 ∣ 528
    norm_num
  · change Nat.Prime 23 ∧ 23 ∣ 529
    norm_num
  · change Nat.Prime 53 ∧ 53 ∣ 530
    norm_num
  · change Nat.Prime 59 ∧ 59 ∣ 531
    norm_num
  · change Nat.Prime 19 ∧ 19 ∣ 532
    norm_num
  · change Nat.Prime 13 ∧ 13 ∣ 533
    norm_num
  · change Nat.Prime 3 ∧ 3 ∣ 534
    norm_num
  · change Nat.Prime 107 ∧ 107 ∣ 535
    norm_num
  · change Nat.Prime 67 ∧ 67 ∣ 536
    norm_num
  · change Nat.Prime 179 ∧ 179 ∣ 537
    norm_num
  · change Nat.Prime 269 ∧ 269 ∣ 538
    norm_num
  · change Nat.Prime 7 ∧ 7 ∣ 539
    norm_num
  · change Nat.Prime 2 ∧ 2 ∣ 540
    norm_num

set_option maxHeartbeats 800000 in
theorem interval11744 : Matching 11744 33 := by
  refine ⟨certB.get, List.nodup_iff_injective_get.mp (by decide : certB.Nodup), ?_⟩
  intro i
  fin_cases i
  · change Nat.Prime 367 ∧ 367 ∣ 11744
    norm_num
  · change Nat.Prime 29 ∧ 29 ∣ 11745
    norm_num
  · change Nat.Prime 839 ∧ 839 ∣ 11746
    norm_num
  · change Nat.Prime 691 ∧ 691 ∣ 11747
    norm_num
  · change Nat.Prime 89 ∧ 89 ∣ 11748
    norm_num
  · change Nat.Prime 31 ∧ 31 ∣ 11749
    norm_num
  · change Nat.Prime 47 ∧ 47 ∣ 11750
    norm_num
  · change Nat.Prime 3917 ∧ 3917 ∣ 11751
    norm_num
  · change Nat.Prime 113 ∧ 113 ∣ 11752
    norm_num
  · change Nat.Prime 23 ∧ 23 ∣ 11753
    norm_num
  · change Nat.Prime 653 ∧ 653 ∣ 11754
    norm_num
  · change Nat.Prime 2351 ∧ 2351 ∣ 11755
    norm_num
  · change Nat.Prime 2939 ∧ 2939 ∣ 11756
    norm_num
  · change Nat.Prime 3919 ∧ 3919 ∣ 11757
    norm_num
  · change Nat.Prime 5879 ∧ 5879 ∣ 11758
    norm_num
  · change Nat.Prime 1069 ∧ 1069 ∣ 11759
    norm_num
  · change Nat.Prime 5 ∧ 5 ∣ 11760
    norm_num
  · change Nat.Prime 19 ∧ 19 ∣ 11761
    norm_num
  · change Nat.Prime 5881 ∧ 5881 ∣ 11762
    norm_num
  · change Nat.Prime 1307 ∧ 1307 ∣ 11763
    norm_num
  · change Nat.Prime 17 ∧ 17 ∣ 11764
    norm_num
  · change Nat.Prime 13 ∧ 13 ∣ 11765
    norm_num
  · change Nat.Prime 37 ∧ 37 ∣ 11766
    norm_num
  · change Nat.Prime 41 ∧ 41 ∣ 11767
    norm_num
  · change Nat.Prime 1471 ∧ 1471 ∣ 11768
    norm_num
  · change Nat.Prime 3923 ∧ 3923 ∣ 11769
    norm_num
  · change Nat.Prime 11 ∧ 11 ∣ 11770
    norm_num
  · change Nat.Prime 79 ∧ 79 ∣ 11771
    norm_num
  · change Nat.Prime 3 ∧ 3 ∣ 11772
    norm_num
  · change Nat.Prime 61 ∧ 61 ∣ 11773
    norm_num
  · change Nat.Prime 7 ∧ 7 ∣ 11774
    norm_num
  · change Nat.Prime 157 ∧ 157 ∣ 11775
    norm_num
  · change Nat.Prime 2 ∧ 2 ∣ 11776
    norm_num

#print axioms matching_iff_hall
#print axioms obstruction
#print axioms matching_iff_repeated
#print axioms weight_hall
#print axioms matching_of_peel_weight
#print axioms fractional_hall
#print axioms matching_of_peel_shortfall
#print axioms grimm_of_shortfall
#print axioms positive_shortfall_example
#print axioms strict_threshold_example
#print axioms interval524
#print axioms interval11744
end
end MorePrimeProjects
