import Divisor
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
Divisor intervals for either signed Giuga congruence. The key estimate
uses an integer cofactor congruence, so it needs no real approximation.
-/

namespace Giuga.Divisor
open Finset

theorem numerator_ratio {n : ℕ} (hn : n ≠ 0) :
    (numerator n : ℚ) / (n : ℚ) = ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
  unfold numerator
  rw [Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun p hp => ?_
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hne := (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hn), div_mul_eq_mul_div, one_mul,
    eq_div_iff (Nat.cast_ne_zero.mpr hne), ← Nat.cast_mul, Nat.div_mul_cancel hd]

/-- If `n = m*d` is composite and `p` is the least prime factor of `m`,
then `p` cannot exceed the current divisor by more than `ω(m) + 1`. -/
theorem prefix_growth {n m d p : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1)
    (hn : Test n e) (hc : ¬ n.Prime) (hmd : m * d = n)
    (hp : p ∈ m.primeFactors) (hmin : ∀ q ∈ m.primeFactors, p ≤ q) :
    p ≤ (m.primeFactors.card + 1) * d := by
  obtain ⟨hp', hpm, hm0⟩ := Nat.mem_primeFactors.mp hp
  have hm : m ∣ n := ⟨d, hmd.symm⟩
  have hn0 := (squarefree he hn).ne_zero
  have hpn : p ∣ n := hpm.trans hm
  have htwo : 2 ≤ n / p := by
    have hid := Nat.div_mul_cancel hpn
    by_cases hz : n / p = 0
    · rw [hz, zero_mul] at hid
      exact (hn0 hid.symm).elim
    by_cases ho : n / p = 1
    · rw [ho, one_mul] at hid
      exact (hc (hid ▸ hp')).elim
    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hz, ho⟩
  have hnum : 2 ≤ numerator m * d := by
    have hterm : m / p ≤ numerator m :=
      single_le_sum (f := fun q => m / q) (fun _ _ => Nat.zero_le _) hp
    have heq : n / p = m / p * d := by
      rw [← hmd, mul_comm m d, Nat.mul_div_assoc _ hpm, mul_comm]
    rw [heq] at htwo
    exact htwo.trans (Nat.mul_le_mul_right d hterm)
  have hbound : m ≤ numerator m * d + 1 := by
    have h := (residue he hn hm).symm.dvd
    rw [Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hm0) hmd.symm,
      ← Int.natCast_mul] at h
    have hle := Int.le_of_dvd (by omega) h
    omega
  have hsum : numerator m * p ≤ m.primeFactors.card * m := by
    unfold numerator
    rw [sum_mul]
    calc
      _ ≤ ∑ _q ∈ m.primeFactors, m := by
        refine sum_le_sum fun q hq => ?_
        exact (Nat.mul_le_mul_left (m / q) (hmin q hq)).trans_eq
          (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hq))
      _ = _ := by rw [sum_const, smul_eq_mul]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hm0)
  calc
    p * m ≤ p * (numerator m * d + 1) := Nat.mul_le_mul_left p hbound
    _ = numerator m * p * d + p := by ring
    _ ≤ m.primeFactors.card * m * d + m * d :=
      Nat.add_le_add (Nat.mul_le_mul_right d hsum)
        (hmd.symm ▸ Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn)
    _ = (m.primeFactors.card + 1) * d * m := by ring

/-- Every multiplicative interval of this width ending inside the range
contains at least one divisor of the prescribed integer. -/
def DenseDivisors (b N : ℕ) : Prop :=
  ∀ y : ℕ, 0 < y → y ≤ N → ∃ d, d ∣ N ∧ d ≤ y ∧ y < b * d

/- The interval induction follows the one in
`ConjectureLab/LehmerTotient/Recovery.lean`. -/
private theorem dense_step {b d p : ℕ} (prev : DenseDivisors b d)
    (hp : 0 < p) (hstep : p ≤ b * d) : DenseDivisors b (p * d) := by
  intro y hy hy'
  by_cases hsmall : y ≤ d
  · obtain ⟨w, hw, hwy, hl⟩ := prev y hy hsmall
    exact ⟨w, dvd_mul_of_dvd_right hw p, hwy, hl⟩
  by_cases hmid : y < p
  · exact ⟨d, dvd_mul_left _ _, le_of_not_ge hsmall, hmid.trans_le hstep⟩
  have hdiv : y / p ≤ d :=
    Nat.le_of_mul_le_mul_left ((Nat.mul_div_le y p).trans hy') hp
  obtain ⟨w, hw, hwy, hl⟩ := prev _ (Nat.div_pos (le_of_not_gt hmid) hp) hdiv
  refine ⟨p*w, Nat.mul_dvd_mul_left p hw,
    (Nat.mul_le_mul_left _ hwy).trans (Nat.mul_div_le y p), ?_⟩
  exact ((Nat.div_lt_iff_lt_mul hp).mp hl).trans_eq (by ring)

/-- The same interval property holds for the product of any initial
segment of the prime divisors in increasing order. -/
theorem prefix_interval {n : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1)
    (hn : Test n e) (hc : ¬ n.Prime) (hbig : 1 < n)
    (s : Finset ℕ) (hsub : s ⊆ n.primeFactors)
    (hinit : ∀ p ∈ s, ∀ q ∈ n.primeFactors, q < p → q ∈ s) :
    DenseDivisors (n.primeFactors.card + 1) (∏ p ∈ s, p) := by
  have hprod := Nat.prod_primeFactors_of_squarefree (squarefree he hn)
  induction s using Finset.induction_on_max with
  | empty =>
    have hpos : 0 < n.primeFactors.card := by
      by_contra! hz
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hz), prod_empty] at hprod
      omega
    rw [prod_empty]
    intro y hy hy'
    exact ⟨1, dvd_refl _, hy, by rw [mul_one]; omega⟩
  | insert p s hmax ih =>
    have hp := hsub (mem_insert_self p s)
    have hs : s ⊆ n.primeFactors := fun _ hq => hsub (mem_insert_of_mem hq)
    have hns : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    have prev := ih hs (by
      intro a ha q hq hqa
      exact (mem_insert.mp (hinit a (mem_insert_of_mem ha) q hq hqa)).resolve_left
        (hqa.trans (hmax a ha)).ne)
    let t := n.primeFactors \ s
    have hpm : p ∈ t := mem_sdiff.mpr ⟨hp, hns⟩
    have hmin : ∀ q ∈ t, p ≤ q := by
      intro q hq
      obtain ⟨hq', hnq⟩ := mem_sdiff.mp hq
      by_contra! hlt
      exact hnq ((mem_insert.mp (hinit p (mem_insert_self p s) q hq' hlt)).resolve_left hlt.ne)
    have hfac : (∏ q ∈ t, q).primeFactors = t :=
      Nat.primeFactors_prod fun q hq => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
    have hmd : (∏ q ∈ t, q) * (∏ q ∈ s, q) = n := (prod_sdiff hs).trans hprod
    have hl := prefix_growth (p := p) he hn hc hmd (by rwa [hfac]) (by rwa [hfac])
    rw [hfac] at hl
    rw [prod_insert hns]
    apply dense_step prev (Nat.prime_of_mem_primeFactors hp).pos
    exact hl.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (card_le_card (show t ⊆ n.primeFactors from sdiff_subset)) _))

theorem divisor_interval {n : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1)
    (hn : Test n e) (hc : ¬ n.Prime) (hbig : 1 < n)
    (y : ℕ) (hy : 0 < y) (hy' : y ≤ n) :
    ∃ d, d ∣ n ∧ d ≤ y ∧ y < (n.primeFactors.card + 1) * d := by
  have hd := prefix_interval he hn hc hbig n.primeFactors (Subset.refl _)
    (fun _ _ _ hq _ => hq)
  rw [Nat.prod_primeFactors_of_squarefree (squarefree he hn)] at hd
  exact hd y hy hy'

#print axioms numerator_ratio
#print axioms prefix_growth
#print axioms prefix_interval
#print axioms divisor_interval

end Giuga.Divisor
