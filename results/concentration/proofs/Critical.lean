import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Integer certificates for two finite ranges of primes. Roots are verified
by raising both sides to the fourth power and clearing denominators.
-/
namespace Peak
open Finset

def primesBetween (q m : ℕ) := (range (m + 1)).filter (fun p => q < p ∧ Nat.Prime p)

theorem mem_primesBetween {p q m : ℕ} :
    p ∈ primesBetween q m ↔ q < p ∧ p ≤ m ∧ p.Prime := by
  simp only [primesBetween, mem_filter, mem_range, Nat.lt_succ_iff]
  tauto

/-- Lower bounds for 10^5 times (2/p)^(7/4), indexed by the prime. -/
def scaledRoot : ℕ → ℕ
  | 3 => 49185
  | 5 => 20118
  | 7 => 11165
  | 11 => 5062
  | 13 => 3779
  | 17 => 2363
  | 19 => 1945
  | 23 => 1392
  | 29 => 928
  | 31 => 825
  | 37 => 605
  | 41 => 506
  | 43 => 465
  | 47 => 398
  | 53 => 323
  | 59 => 267
  | 61 => 252
  | 67 => 214
  | 71 => 193
  | 73 => 184
  | 79 => 160
  | 83 => 147
  | 89 => 130
  | 97 => 112
  | _ => 0

set_option maxHeartbeats 1600000 in
theorem root_certificate : ∀ p ∈ primesBetween 2 97,
    scaledRoot p ^ 4 * p ^ 7 ≤ 2 ^ 7 * 100000 ^ 4 := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem root_sum : ∑ p ∈ primesBetween 2 97, scaledRoot p = 100718 := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem squares_certificate : ∀ q ∈ primesBetween 3 23,
    1000 < ∑ p ∈ primesBetween q 31, 1000 * q ^ 2 / p ^ 2 := by decide +kernel

theorem fourth_pow {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (7 / 4 : ℝ)) ^ (4 : ℕ) = x ^ (7 : ℕ) := by
  rw [← Real.rpow_mul_natCast hx, ← Real.rpow_natCast x 7]
  norm_num

theorem third_lt_half : (2 / 3 : ℝ) ^ (7 / 4 : ℝ) < 1 / 2 := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [fourth_pow (by norm_num)]
  norm_num

theorem root_lower {p : ℕ} (hp : p ∈ primesBetween 2 97) :
    (scaledRoot p : ℝ) / 100000 ≤ (2 / (p : ℝ)) ^ (7 / 4 : ℝ) := by
  have hp0 := (mem_primesBetween.mp hp).2.2.pos
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [fourth_pow (by positivity), div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast root_certificate p hp

/-- A rational margin of 718/100000 is certified before any infinite tail. -/
theorem root_margin :
    (100718 : ℝ) / 100000 ≤ ∑ p ∈ primesBetween 2 97, (2 / (p : ℝ)) ^ (7 / 4 : ℝ) := by
  have h := sum_le_sum (s := primesBetween 2 97) (fun _ hp => root_lower hp)
  rw [← sum_div, ← Nat.cast_sum, root_sum] at h
  exact_mod_cast h

theorem critical_lower :
    1 < ∑ p ∈ primesBetween 2 97, (2 / (p : ℝ)) ^ (7 / 4 : ℝ) :=
  lt_of_lt_of_le (by norm_num) root_margin

theorem small_tail {q : ℕ} (hq : q ∈ primesBetween 3 23) :
    1 < ∑ p ∈ primesBetween q 31, ((q : ℝ) / p) ^ 2 := by
  calc
    1 < (↑(∑ p ∈ primesBetween q 31, 1000 * q ^ 2 / p ^ 2 : ℕ) : ℝ) / 1000 := by
      rw [lt_div_iff₀ (by norm_num), one_mul]
      exact_mod_cast squares_certificate q hq
    _ ≤ _ := by
      rw [Nat.cast_sum, sum_div]
      refine sum_le_sum fun p hp => ?_
      have hp0 := (mem_primesBetween.mp hp).2.2.pos
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_comm ((q : ℝ) ^ 2)]
      exact_mod_cast Nat.div_mul_le_self (1000 * q ^ 2) (p ^ 2)

theorem small_tail_primes {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (h23 : q ≤ 23) :
    1 < ∑ p ∈ primesBetween q 31, ((q : ℝ) / p) ^ 2 :=
  small_tail (mem_primesBetween.mpr ⟨by omega, h23, hq⟩)

/-- A pair of consecutive relative increases by at most 6/5 suffices. -/
theorem pair_tail {q p₁ p₂ : ℝ} (hq : 0 < q) (h₁ : q < p₁)
    (h₁' : p₁ ≤ 6 * q / 5) (h₂ : p₁ < p₂) (h₂' : p₂ ≤ 6 * p₁ / 5) :
    1 < (q / p₁) ^ 2 + (q / p₂) ^ 2 := by
  have h₁₀ := hq.trans h₁
  have h₂₀ := h₁₀.trans h₂
  have h₃ : 5 / 6 ≤ q / p₁ := by rw [le_div_iff₀ h₁₀]; linarith
  have h₄ : 25 / 36 ≤ q / p₂ := by rw [le_div_iff₀ h₂₀]; linarith
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < (5 / 6) ^ 2 + (25 / 36) ^ 2)
    (add_le_add (pow_le_pow_left₀ (by norm_num) h₃ 2) (pow_le_pow_left₀ (by norm_num) h₄ 2))

theorem large_tail {q p₁ p₂ : ℕ} (hq : 25 ≤ q) (h₁ : q < p₁)
    (h₁' : 5 * p₁ ≤ 6 * q) (h₂ : p₁ < p₂) (h₂' : 5 * p₂ ≤ 6 * p₁) :
    1 < ((q : ℝ) / p₁) ^ 2 + ((q : ℝ) / p₂) ^ 2 := by
  refine pair_tail (by exact_mod_cast (show 0 < q by omega)) (by exact_mod_cast h₁)
    ?_ (by exact_mod_cast h₂) ?_
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast h₁'
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast h₂'

/-- A relative prime-gap hypothesis is used only for q ≥ 25.
For smaller primes the integer certificate above suffices. -/
theorem prime_tail_square
    (next : ∀ n : ℕ, 25 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n)
    {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) :
    1 < ∑ p ∈ primesBetween q (max 31 (36 * q / 25)), ((q : ℝ) / p) ^ 2 := by
  by_cases hsmall : q ≤ 23
  · refine (small_tail_primes hq h5 hsmall).trans_le
      (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    intro p hp
    obtain ⟨hqp, hpm, hprime⟩ := mem_primesBetween.mp hp
    exact mem_primesBetween.mpr ⟨hqp, hpm.trans (le_max_left _ _), hprime⟩
  have h25 : 25 ≤ q := by
    have := hq.eq_two_or_odd
    omega
  obtain ⟨p₁, hp₁, h₁, h₁'⟩ := next q h25
  obtain ⟨p₂, hp₂, h₂, h₂'⟩ := next p₁ (h25.trans h₁.le)
  have hm : p₂ ≤ max 31 (36 * q / 25) := by omega
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ primesBetween q (max 31 (36 * q / 25)) := by
    intro p hp
    rcases mem_insert.mp hp with h | h
    · subst p
      exact mem_primesBetween.mpr ⟨h₁, h₂.le.trans hm, hp₁⟩
    · rw [mem_singleton.mp h]
      exact mem_primesBetween.mpr ⟨h₁.trans h₂, hm, hp₂⟩
  refine lt_of_lt_of_le ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_pair h₂.ne]
  exact large_tail h25 h₁ h₁' h₂ h₂'

theorem prime_tail_real
    (next : ∀ n : ℕ, 25 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n)
    {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) {s : ℝ} (hs : s ≤ 2) :
    1 < ∑ p ∈ primesBetween q (max 31 (36 * q / 25)), ((q : ℝ) / p) ^ s := by
  refine (prime_tail_square next hq h5).trans_le (sum_le_sum fun p hp => ?_)
  have hq0 := hq.pos
  have hp0 := (mem_primesBetween.mp hp).2.2.pos
  have hlt : (q : ℝ) < p := by exact_mod_cast (mem_primesBetween.mp hp).1
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
    ((div_lt_one (by positivity)).mpr hlt).le hs

theorem third_bound {s : ℝ} (hs : 7 / 4 ≤ s) : (2 / 3 : ℝ) ^ s < 1 / 2 :=
  lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs)
    third_lt_half

/-- At the critical exponent it is enough for a partial sum over p > 2
to exceed twice the contribution of 3. -/
theorem third_tail {s : ℝ} {m : ℕ} (hm : 3 ≤ m)
    (h : 2 * (2 / 3 : ℝ) ^ s < ∑ p ∈ primesBetween 2 m, (2 / (p : ℝ)) ^ s) :
    1 < ∑ p ∈ primesBetween 3 m, (3 / (p : ℝ)) ^ s := by
  have heq : primesBetween 2 m = insert 3 (primesBetween 3 m) := by
    ext p
    simp only [mem_primesBetween, mem_insert]
    constructor
    · rintro ⟨h2, hpm, hp⟩
      by_cases h3 : p = 3
      · exact Or.inl h3
      exact Or.inr ⟨by omega, hpm, hp⟩
    · rintro (rfl | ⟨h3, hpm, hp⟩)
      · exact ⟨by decide, hm, by decide⟩
      exact ⟨by omega, hpm, hp⟩
  have hnot : 3 ∉ primesBetween 3 m := fun h3 => (mem_primesBetween.mp h3).1.false
  have hfactor : (∑ p ∈ primesBetween 3 m, (2 / (p : ℝ)) ^ s) =
      (2 / 3 : ℝ) ^ s * ∑ p ∈ primesBetween 3 m, (3 / (p : ℝ)) ^ s := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← Real.mul_rpow (by norm_num) (by positivity), ← mul_div_assoc]
    norm_num
  rw [heq, sum_insert hnot, hfactor, Nat.cast_ofNat] at h
  have hpos : 0 < (2 / 3 : ℝ) ^ s := by positivity
  apply (mul_lt_mul_iff_right₀ hpos).mp
  linarith

/-- The critical partial sums need only approach one from below.
No assumption that a finite sum attains one is used. -/
theorem third_tail_exists {s : ℝ} (hs : 7 / 4 ≤ s)
    (h : ∀ r : ℝ, r < 1 → ∃ m : ℕ, 3 ≤ m ∧ r < ∑ p ∈ primesBetween 2 m, (2 / (p : ℝ)) ^ s) :
    ∃ m : ℕ, 1 < ∑ p ∈ primesBetween 3 m, (3 / (p : ℝ)) ^ s := by
  obtain ⟨m, hm, ht⟩ := h (2 * (2 / 3 : ℝ) ^ s) (by linarith [third_bound hs])
  exact ⟨m, third_tail hm ht⟩

theorem tail_antitone {q m : ℕ} (hq : 0 < q) {s t : ℝ} (hst : s ≤ t) :
    (∑ p ∈ primesBetween q m, ((q : ℝ) / p) ^ t) ≤
      ∑ p ∈ primesBetween q m, ((q : ℝ) / p) ^ s := by
  refine sum_le_sum fun p hp => ?_
  have hp0 := (mem_primesBetween.mp hp).2.2.pos
  have hlt : (q : ℝ) < p := by exact_mod_cast (mem_primesBetween.mp hp).1
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
    ((div_lt_one (by positivity)).mpr hlt).le hst

theorem threshold_lower {s : ℝ}
    (h : (∑ p ∈ primesBetween 2 97, (2 / (p : ℝ)) ^ s) ≤ 1) : 7 / 4 < s := by
  by_contra! hle
  have hsum := tail_antitone (m := 97) (by decide : 0 < 2) hle
  rw [Nat.cast_ofNat] at hsum
  exact critical_lower.not_ge (hsum.trans h)

/-- Conditional finite witnesses for all primes after 2, including the range
below 7/4 by monotonicity. -/
theorem prime_tail_exists
    (next : ∀ n : ℕ, 25 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n)
    {s : ℝ} (hs : s ≤ 2)
    (h : ∀ r : ℝ, r < 1 → ∃ m : ℕ, 3 ≤ m ∧ r < ∑ p ∈ primesBetween 2 m, (2 / (p : ℝ)) ^ s)
    {q : ℕ} (hq : q.Prime) (h2 : 2 < q) :
    ∃ m : ℕ, 1 < ∑ p ∈ primesBetween q m, ((q : ℝ) / p) ^ s := by
  by_cases h3 : q = 3
  · subst q
    simp only [Nat.cast_ofNat]
    rcases le_total (7 / 4 : ℝ) s with hge | hle
    · exact third_tail_exists hge h
    have hsum := tail_antitone (m := 97) (by decide : 0 < 3) hle
    rw [Nat.cast_ofNat] at hsum
    exact ⟨97, (third_tail (by decide : 3 ≤ 97)
      (by linarith [critical_lower, third_lt_half] :
        2 * (2 / 3 : ℝ) ^ (7 / 4 : ℝ) <
          ∑ p ∈ primesBetween 2 97, (2 / (p : ℝ)) ^ (7 / 4 : ℝ))).trans_le hsum⟩
  have := hq.eq_two_or_odd
  exact ⟨_, prime_tail_real next hq (by omega) hs⟩

end Peak
