import Separation
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
A gap between the two classes of reciprocal sums, according as 2 is
omitted or included. The odd bound works for every finite set of odd
integers at least three, without requiring primality.
-/

namespace ReciprocalLaw
open Finset

/-- The first term is 4/9 instead of 1/2, saving 1/18. The subsequent
majorants telescope, leaving a positive remainder for a finite sum. -/
theorem odd_squares (m : ℕ) :
    (∑ j ∈ range (m + 1), (2 / ((2 * j + 3 : ℕ) : ℚ)) ^ 2) +
      1 / ((m : ℚ) + 2) ≤ 17 / 18 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, add_assoc]
    have bound : (2 / ((2 * (m + 1) + 3 : ℕ) : ℚ)) ^ 2 + 1 / ((m.succ : ℚ) + 2) ≤
        1 / ((m : ℚ) + 2) := by
      push_cast
      field_simp
      linarith
    exact (add_le_add_right bound _).trans ih

theorem finite_odd_squares {F : Finset ℕ} (hF : ∀ p ∈ F, 3 ≤ p ∧ Odd p) :
    (∑ p ∈ F, (2 / (p : ℚ)) ^ 2) < 17 / 18 := by
  let m := ∑ p ∈ F, p
  let g : ℕ → ℕ := fun j => 2 * j + 3
  have hsub : F ⊆ (range (m + 1)).image g := by
    intro p hp
    obtain ⟨hp3, hpodd⟩ := hF p hp
    have hpm : p ≤ m := single_le_sum (f := id) (fun i _ => Nat.zero_le i) hp
    have hpmod := Nat.odd_iff.mp hpodd
    refine mem_image.mpr ⟨p / 2 - 1, mem_range.mpr (by omega), ?_⟩
    unfold g
    omega
  have hg : Set.InjOn g ↑(range (m + 1)) := by
    intro i _ j _ hij
    unfold g at hij
    omega
  calc
    _ ≤ ∑ p ∈ (range (m + 1)).image g, (2 / (p : ℚ)) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ < 17 / 18 := by
      rw [sum_image hg]
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (odd_squares m)

/-- Every extra power saves a factor 2/3 on the odd side. -/
theorem finite_odd_gap {k : ℕ} {F : Finset ℕ} (hk : 2 ≤ k)
    (hF : ∀ p ∈ F, 3 ≤ p ∧ Odd p) :
    (∑ p ∈ F, (2 / (p : ℚ)) ^ k) < (2 / 3) ^ (k - 2) * (17 / 18) := by
  calc
    _ ≤ (2 / 3 : ℚ) ^ (k - 2) * ∑ p ∈ F, (2 / (p : ℚ)) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have h3 : (3 : ℚ) ≤ p := by exact_mod_cast (hF p hp).1
      have hle : (2 : ℚ) / p ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
      have hpow := pow_le_pow_left₀ (by positivity) hle (k - 2)
      have hsplit : (2 / (p : ℚ)) ^ k = (2 / (p : ℚ)) ^ (k - 2) * (2 / (p : ℚ)) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ < _ := mul_lt_mul_of_pos_left (finite_odd_squares hF) (by positivity)

theorem finite_even_gap {k : ℕ} {F : Finset ℕ} (h : 2 ∈ F) :
    1 ≤ ∑ p ∈ F, (2 / (p : ℚ)) ^ k := by
  have hle := single_le_sum (s := F) (f := fun p : ℕ => (2 / (p : ℚ)) ^ k)
    (fun _ _ => by positivity) h
  norm_num at hle
  exact hle

theorem scaled_S (k n : ℕ) :
    (2 : ℚ) ^ k * S k n = ∑ p ∈ n.primeFactors, (2 / (p : ℚ)) ^ k := by
  unfold S
  rw [mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [div_pow, ← mul_div_assoc, mul_one]

theorem odd_gap_strong {k n : ℕ} (hk : 2 ≤ k) (hn : Odd n) :
    (2 : ℚ) ^ k * S k n < (2 / 3) ^ (k - 2) * (17 / 18) := by
  rw [scaled_S]
  apply finite_odd_gap hk
  intro p hp
  have hodd := hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hmod := Nat.odd_iff.mp hodd
  exact ⟨by omega, hodd⟩

theorem odd_gap {k n : ℕ} (hk : 2 ≤ k) (hn : Odd n) :
    (2 : ℚ) ^ k * S k n ≤ 17 / 18 := by
  have hpow : (2 / 3 : ℚ) ^ (k - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact (odd_gap_strong hk hn).le.trans (mul_le_of_le_one_left (by norm_num) hpow)

theorem even_gap {k n : ℕ} (hn : Even n) (hn0 : n ≠ 0) :
    1 ≤ (2 : ℚ) ^ k * S k n := by
  rw [scaled_S]
  exact finite_even_gap (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hn.two_dvd, hn0⟩)


/-- For any selection of primes, the associated series converges when k ≥ 2.
The first binary choice can be recovered from the value of the series. -/
theorem selection_bounds {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℝ}
    (hf : ∀ p, f p = 0 ∨ p.Prime ∧ f p = 1 / (p : ℝ) ^ k) :
    Summable f ∧
      (2 : ℝ) ^ k * f 2 ≤ 2 ^ k * ∑' p, f p ∧
      (2 : ℝ) ^ k * ∑' p, f p ≤ 2 ^ k * f 2 + (2 / 3) ^ (k - 2) * (17 / 18) := by
  classical
  let g : ℕ → ℝ := fun p => if p = 2 then 0 else 2 ^ k * f p
  have hf0 (p : ℕ) : 0 ≤ f p := by
    rcases hf p with h | ⟨_, h⟩ <;> rw [h]; positivity
  have hg0 : 0 ≤ g := by
    intro p
    change 0 ≤ if p = 2 then (0 : ℝ) else 2 ^ k * f p
    split
    · exact le_rfl
    · exact mul_nonneg (by positivity) (hf0 p)
  have hbound (s : Finset ℕ) : ∑ p ∈ s, g p ≤ (2 / 3 : ℝ) ^ (k - 2) * (17 / 18) := by
    let F := s.filter (fun p => p ≠ 2 ∧ f p ≠ 0)
    have hF : ∀ p ∈ F, 3 ≤ p ∧ Odd p := by
      intro p hp
      obtain ⟨_, hp2, hp0⟩ := mem_filter.mp hp
      have hprime := ((hf p).resolve_left hp0).1
      have := hprime.two_le
      exact ⟨by omega, hprime.odd_of_ne_two hp2⟩
    have heq : ∑ p ∈ s, g p = ∑ p ∈ F, (2 / (p : ℝ)) ^ k := by
      unfold F
      rw [sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases h2 : p = 2
      · simp [g, h2]
      by_cases h0 : f p = 0
      · simp [g, h2, h0]
      simp only [g, ite_eq_right h2, ite_eq_left (And.intro h2 h0)]
      rw [((hf p).resolve_left h0).2, div_pow, ← mul_div_assoc, mul_one]
    rw [heq]
    have hx := (Rat.cast_le (K := ℝ)).mpr (finite_odd_gap hk hF).le
    push_cast at hx
    exact hx
  have hg := summable_of_sum_le hg0 hbound
  have hsum : HasSum (fun p => (2 : ℝ) ^ k * f p) (2 ^ k * f 2 + ∑' p, g p) := by
    apply ((hasSum_ite_eq (2 : ℕ) ((2 : ℝ) ^ k * f 2)).add hg.hasSum).congr_fun
    intro p
    by_cases h : p = 2 <;> simp [g, h]
  have hs : Summable f := (summable_mul_left_iff (by positivity : (2 : ℝ) ^ k ≠ 0)).mp hsum.summable
  refine ⟨hs, mul_le_mul_of_nonneg_left (le_hasSum hs.hasSum 2 (fun p _ => hf0 p))
    (by positivity), ?_⟩
  rw [(hs.hasSum.mul_left _).unique hsum]
  exact add_le_add_right (hg.tsum_le_of_sum_le hbound) _

theorem selection_gap {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℝ}
    (hf : ∀ p, f p = 0 ∨ p.Prime ∧ f p = 1 / (p : ℝ) ^ k) :
    (2 : ℝ) ^ k * ∑' p, f p ∉ Set.Ioo ((2 / 3) ^ (k - 2) * (17 / 18)) 1 := by
  obtain ⟨_, hlo, hhi⟩ := selection_bounds hk hf
  intro hx
  rcases hf 2 with h | ⟨_, h⟩
  · rw [h, mul_zero, zero_add] at hhi
    exact hx.1.not_ge hhi
  · rw [h, Nat.cast_ofNat, ← mul_div_assoc, mul_one, div_self (by positivity)] at hlo
    exact hx.2.not_ge hlo

end ReciprocalLaw
