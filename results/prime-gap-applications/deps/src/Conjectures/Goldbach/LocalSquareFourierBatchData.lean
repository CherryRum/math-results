module
public import Conjectures.Goldbach.LocalSquareFourierExampleData
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace LocalGoldbach.SquareFourierBatch
open Finset SquareFourierExample

def prefixSums (s : ℤ) : List ℤ → List ℤ
  | [] => [s]
  | a :: rest => s :: prefixSums (s+a) rest

private theorem prefixSums_eq (s : ℤ) (a : List ℤ) :
    prefixSums s a = a.scanl (· + ·) s := by
  induction a generalizing s with simp [prefixSums, *]

/-- Evaluate each zero-padded box coefficient as a difference of prefix sums. -/
def prefixBox (h : ℕ) (a : List ℤ) : List ℤ :=
  let prefixes := prefixSums 0 a
  (List.range (a.length+h-1)).map fun i =>
    prefixes.getD (min (i+1) a.length) 0 - prefixes.getD (min (i+1-h) a.length) 0

private theorem sum_take_eq (a : List ℤ) (i : ℕ) :
    (a.take i).sum = ∑ j ∈ range i, a.getD j 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ← ih]
    by_cases hi : i < a.length
    · rw [List.take_succ_eq_append_getElem hi, List.sum_append,
        List.getD_eq_getElem a 0 hi]
      simp
    · rw [List.take_of_length_le (l := a) (by omega : a.length ≤ i+1),
        List.take_of_length_le (l := a) (by omega : a.length ≤ i),
        List.getD_eq_default a 0 (by omega : a.length ≤ i), add_zero]

private theorem prefix_eq (a : List ℤ) (i : ℕ) :
    (a.scanl (· + ·) 0).getD (min i a.length) 0 = ∑ j ∈ range i, a.getD j 0 := by
  rw [List.getD_eq_getElem _ 0 (by simp), List.getElem_scanl, ← List.sum_eq_foldl]
  rw [show a.take (min i a.length) = a.take i by
    by_cases h : i ≤ a.length
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega), List.take_length,
        List.take_of_length_le (by omega : a.length ≤ i)]]
  exact sum_take_eq a i

theorem prefixBox_eq_boxPass (h : ℕ) (a : List ℤ) : prefixBox h a = boxPass h a := by
  apply List.ext_getElem
  · simp [prefixBox, boxPass]
  · intro i hi hi'
    simp only [prefixBox, boxPass, List.getElem_map, List.getElem_range, prefixSums_eq, prefix_eq]
    rw [← sum_Ico_eq_sub _ (show i+1-h ≤ i+1 by omega), ← sum_filter]
    symm
    refine sum_bij (fun j _ => i-j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      simp only [mem_filter, mem_range] at hj
      simp only [mem_Ico]
      omega
    · intro j hj k hk he
      simp only [mem_filter, mem_range] at hj hk
      omega
    · intro j hj
      simp only [mem_Ico] at hj
      refine ⟨i-j, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      omega

/-- A prime power can be tested at the single exponent given by the
integer logarithm in base `minFac`. -/
def PowerAt (m : ℕ) : Prop :=
  2 ≤ m ∧ m = m.minFac ^ Nat.log m.minFac m

instance (m : ℕ) : Decidable (PowerAt m) := by unfold PowerAt; infer_instance

theorem powerAt_iff (m : ℕ) : PowerAt m ↔ IsPrimePow m := by
  rw [isPrimePow_nat_iff_bounded_log_minFac]
  constructor
  · rintro ⟨hm, he⟩
    have hk : 0 < Nat.log m.minFac m := by
      by_contra! h
      rw [show Nat.log m.minFac m = 0 by omega, pow_zero] at he
      omega
    have hb := (Nat.minFac_prime (show m ≠ 1 by omega)).two_le
    exact ⟨_, Nat.log_anti_left (by decide : 1 < 2) hb, hk, he⟩
  · rintro ⟨k, h₂, hk, he⟩
    have hm : 2 ≤ m := by
      have hpow : IsPrimePow m :=
        (isPrimePow_nat_iff_bounded_log_minFac m).mpr ⟨k, h₂, hk, he⟩
      exact hpow.two_le
    have hb := (Nat.minFac_prime (show m ≠ 1 by omega)).one_lt
    have hlog : Nat.log m.minFac m = k := by
      conv_lhs => arg 2; rw [he]
      exact Nat.log_pow hb k
    exact ⟨hm, hlog.symm ▸ he⟩

/-- Four times the model coefficient, with separate values for the two
proper-prime-power bases in this range. -/
def numerator (m : ℕ) : ℤ :=
  if PowerAt m then
    if m.minFac = 3 then 0 else if m.minFac = 7 then 4 else 35
  else -4

def model (n : ℕ) : List ℤ :=
  (List.range (2*n)).map (fun j => numerator (n^2+j+1))

theorem model_length (n : ℕ) : (model n).length = 2*n := by simp [model]

/-- Arithmetic checks consumed by the analytic certificate for one block. -/
def RowValid (n : ℕ) : Prop :=
  (∀ j : Fin (2*n), let m := n^2+j.val+1
    PowerAt m → (m.minFac = m ∨ m.minFac = 3 ∨ m.minFac = 7)) ∧
  ((range (2*n)).filter (fun j => PowerAt (n^2+j+1))).card ≤ 33 ∧
  ((prefixBox 96 (model n)).map (fun x => x^2)).sum < 36*(4*96:ℤ)^2

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem row_table (n : ℕ) (hlo : 112 ≤ n) (hhi : n ≤ 143) : RowValid n := by
  interval_cases n <;> refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

#print axioms row_table
end LocalGoldbach.SquareFourierBatch
