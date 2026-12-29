module

public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic

@[expose] public section

namespace LocalGoldbach.LegendreConic

/-- The graph x = r*y on the modular grid is invariant under (x,y) ↦ (d*y,x). -/
theorem stable_iff {m : ℕ} (r d : ZMod m) :
    (∀ x y : ZMod m, x = r * y → d * y = r * x) ↔ r ^ 2 = d := by
  constructor
  · intro h
    simpa [pow_two] using (h r 1 (by simp)).symm
  · rintro rfl x y rfl
    ring

/-- Precisely one pair of opposite invertible slopes, with every root accounted for. -/
def SinglePair (m : ℕ) (d : ℤ) : Prop :=
  ∃ r : ZMod m, IsUnit r ∧ r ^ 2 = (d : ZMod m) ∧
    ∀ s : ZMod m, s ^ 2 = (d : ZMod m) → s = r ∨ s = -r

def ThreeConics (m : ℕ) : Prop :=
  SinglePair m (-1) ∨ SinglePair m (-2) ∨ SinglePair m 2

private theorem trivial_involutions {m : ℕ} {d : ℤ} (h : SinglePair m d)
    (u : ZMod m) (hu : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  obtain ⟨r, hr, hsq, hall⟩ := h
  have hh := hall (r * u) (by rw [mul_pow, hu, mul_one, hsq])
  rcases hh with h | h
  · exact Or.inl (hr.mul_left_cancel (by simpa using h : r * u = r * 1))
  · exact Or.inr (hr.mul_left_cancel (by simpa using h : r * u = r * (-1)))

private theorem no_coprime_split {a b : ℕ} (ha : 2 < a) (hb : 2 < b)
    (hab : a.Coprime b) {d : ℤ} (h : SinglePair (a * b) d) : False := by
  let e := ZMod.chineseRemainder hab
  let v : ZMod a × ZMod b := (1, -1)
  have hv : v ^ 2 = 1 := by ext <;> simp [v]
  have hsq : (e.symm v) ^ 2 = 1 := by rw [← map_pow, hv, map_one]
  have : Fact (2 < a) := ⟨ha⟩
  have : Fact (2 < b) := ⟨hb⟩
  rcases trivial_involutions h _ hsq with hpos | hneg
  · have hh : v = 1 := by simpa using congrArg e hpos
    exact ZMod.neg_one_ne_one (congrArg Prod.snd hh)
  · have hh : v = -1 := by simpa using congrArg e hneg
    exact ZMod.neg_one_ne_one (congrArg Prod.fst hh).symm

/-- CRT excludes every number having two different prime divisors; repeated factors
are allowed in this statement. -/
theorem primePower_of_singlePair {m : ℕ} (hm : 2 < m) (ho : Odd m)
    {d : ℤ} (h : SinglePair m d) : IsPrimePow m := by
  let p := m.minFac
  let a := p ^ m.factorization p
  let b := m / a
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hm0 : m ≠ 0 := by omega
  have hab : a * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hm0).pow_left _
  have hapos : 1 < a := Nat.one_lt_pow (hp.factorization_pos_of_dvd hm0 (Nat.minFac_dvd m)).ne' hp.one_lt
  have hbpos : 0 < b := Nat.ordCompl_pos p hm0
  by_cases hb : b = 1
  · apply (isPrimePow_iff_minFac_pow_factorization_eq (by omega)).mpr
    simpa [hb] using hab
  · have noTwo : ¬2 ∣ m := by obtain ⟨k, hk⟩ := ho; omega
    have ha2 : a ≠ 2 := fun he => noTwo ⟨b, by simpa [he] using hab.symm⟩
    have hb2 : b ≠ 2 := fun he => noTwo ⟨a, by simpa [he, Nat.mul_comm] using hab.symm⟩
    exact (no_coprime_split (by omega : 2 < a) (by omega : 2 < b) hcop (hab ▸ h)).elim

private theorem prime_pair {p : ℕ} [Fact p.Prime] (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) (hs : IsSquare (d : ZMod p)) : SinglePair p d := by
  obtain ⟨r, hr⟩ := hs
  have hsq : r ^ 2 = (d : ZMod p) := by simpa [pow_two] using hr.symm
  have hr0 : r ≠ 0 := by intro hz; simp [hz] at hsq; exact hd hsq.symm
  exact ⟨r, isUnit_iff_ne_zero.mpr hr0, hsq, fun s h => sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans hsq.symm)⟩

theorem threeConics_of_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : ThreeConics p := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : p ≠ 2 := by omega
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hne
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hh
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hh)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  by_cases h4 : p % 4 ≠ 3
  · exact Or.inl (prime_pair (-1) (by simp) (by simpa using ZMod.exists_sq_eq_neg_one_iff.mpr h4))
  by_cases h3 : p % 8 = 3
  · exact Or.inr (Or.inl (prime_pair (-2) (by simpa using htwo) (by
      simpa using (ZMod.exists_sq_eq_neg_two_iff hne).mpr (Or.inr h3))))
  · exact Or.inr (Or.inr (prime_pair 2 (by simpa using htwo) (by
      simpa using (ZMod.exists_sq_eq_two_iff hne).mpr (Or.inr (by omega)))))

theorem prime_iff_squarefree_threeConics {m : ℕ} (hm : 2 < m) (ho : Odd m) :
    m.Prime ↔ Squarefree m ∧ ThreeConics m := by
  refine ⟨fun hp => ⟨hp.squarefree, threeConics_of_prime hp hm⟩, ?_⟩
  rintro ⟨hs, h | h | h⟩ <;>
    exact Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, primePower_of_singlePair hm ho h⟩

/-- The cardinal of all graph slopes on the modular grid satisfying the conic equation. -/
noncomputable def rootCount (m : ℕ) (d : ℤ) : ℕ :=
  Nat.card {r : ZMod m // r ^ 2 = (d : ZMod m)}

theorem rootCount_mul {a b : ℕ} (hab : a.Coprime b) (d : ℤ) :
    rootCount (a*b) d = rootCount a d * rootCount b d := by
  let e := ZMod.chineseRemainder hab
  refine (Nat.card_congr (β := {x : ZMod a // x ^ 2 = (d : ZMod a)} ×
      {y : ZMod b // y ^ 2 = (d : ZMod b)}) ?_).trans (Nat.card_prod _ _)
  exact {
    toFun := fun ⟨r, hr⟩ => by
      have h : (e r) ^ 2 = (d : ZMod a × ZMod b) := by rw [← map_pow, hr, map_intCast]
      exact (⟨(e r).1, congrArg Prod.fst h⟩, ⟨(e r).2, congrArg Prod.snd h⟩)
    invFun := fun v =>
      ⟨e.symm (v.1.val, v.2.val), by
        have hh : (v.1.val, v.2.val) ^ 2 = (d : ZMod a × ZMod b) := Prod.ext v.1.prop v.2.prop
        rw [← map_pow, hh, map_intCast]⟩
    left_inv := by
      rintro ⟨r, hr⟩
      apply Subtype.ext
      exact e.symm_apply_apply r
    right_inv := fun v => by
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst (e.apply_symm_apply (v.1.val, v.2.val))
      · apply Subtype.ext
        exact congrArg Prod.snd (e.apply_symm_apply (v.1.val, v.2.val)) }

private theorem rootCount_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) :
    rootCount p d = (if IsSquare (d : ZMod p) then 2 else 0) := by
  classical
  have hh := legendreSym.card_sqrts p hp2 d
  rw [Set.toFinset_card] at hh
  unfold rootCount
  rw [Nat.card_eq_fintype_card]
  split_ifs with h
  · rw [(legendreSym.eq_one_iff p hd).mpr h] at hh
    exact_mod_cast hh
  · rw [(legendreSym.eq_neg_one_iff p).mpr h] at hh
    change (Fintype.card {r : ZMod p // r ^ 2 = (d : ZMod p)} : ℤ) = -1 + 1 at hh
    omega

theorem slope_counts_of_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (rootCount p (-1), rootCount p (-2), rootCount p 2) =
      (if p % 4 = 3 then 0 else 2,
       if p % 8 = 1 ∨ p % 8 = 3 then 2 else 0,
       if p % 8 = 1 ∨ p % 8 = 7 then 2 else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by obtain ⟨k, hk⟩ := ho; omega
  have ht : (2 : ZMod p) ≠ 0 := by
    intro hh
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hh)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exact hp.ne_one h
    · exact hp2 h
  rw [rootCount_prime hp2 (-1) (by simp), rootCount_prime hp2 (-2) (by simpa using ht),
      rootCount_prime hp2 2 (by simpa using ht)]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, ZMod.exists_sq_eq_neg_one_iff,
    ZMod.exists_sq_eq_neg_two_iff hp2, ZMod.exists_sq_eq_two_iff hp2, ite_not]

private theorem prime_counts_even {p : ℕ} (hp : p.Prime) (ho : Odd p) {d : ℤ}
    (hd : d = -1 ∨ d = -2 ∨ d = 2) : 2 ∣ rootCount p d := by
  have h := slope_counts_of_prime hp ho
  simp only [Prod.mk.injEq] at h
  rcases hd with rfl | rfl | rfl
  · rw [h.1]; split <;> decide
  · rw [h.2.1]; split <;> decide
  · rw [h.2.2]; split <;> decide

private theorem counts_even {m : ℕ} (hm : 1 < m) (ho : Odd m) (hs : Squarefree m)
    {d : ℤ} (hd : d = -1 ∨ d = -2 ∨ d = 2) : 2 ∣ rootCount m d := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hprod : p * (m / p) = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hcop := Nat.coprime_of_squarefree_mul (hprod.symm ▸ hs)
  rw [← hprod, rootCount_mul hcop]
  exact dvd_mul_of_dvd_left (prime_counts_even hp (ho.of_dvd_nat (Nat.minFac_dvd m)) hd) _

private theorem four_dvd_composite_count {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hs : Squarefree m) (hn : ¬m.Prime) {d : ℤ} (hd : d = -1 ∨ d = -2 ∨ d = 2) :
    4 ∣ rootCount m d := by
  let p := m.minFac
  let b := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hprod : p * b = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hs' : Squarefree (p * b) := hprod.symm ▸ hs
  have hbp : 1 < b := by
    by_contra! hb
    interval_cases b
    · simp_all; omega
    · simp_all
  have hbdiv : b ∣ m := ⟨p, by simpa [Nat.mul_comm] using hprod.symm⟩
  rw [← hprod, rootCount_mul (Nat.coprime_of_squarefree_mul hs')]
  exact Nat.mul_dvd_mul (prime_counts_even hp (ho.of_dvd_nat (Nat.minFac_dvd m)) hd)
    (counts_even hbp (ho.of_dvd_nat hbdiv) (Nat.squarefree_mul_iff.mp hs').2.2 hd)

private theorem four_dvd_composite_sum {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hs : Squarefree m) (hn : ¬m.Prime) :
    4 ∣ rootCount m (-1) + rootCount m (-2) + rootCount m 2 :=
  dvd_add (dvd_add (four_dvd_composite_count hm ho hs hn (by simp))
    (four_dvd_composite_count hm ho hs hn (by simp))) (four_dvd_composite_count hm ho hs hn (by simp))

/-- Adding the three slope counts modulo four gives a single unsigned prime indicator. -/
theorem prime_iff_slope_sum {m : ℕ} (hm : 2 < m) (ho : Odd m) (hs : Squarefree m) :
    m.Prime ↔ (rootCount m (-1) + rootCount m (-2) + rootCount m 2) % 4 = 2 := by
  constructor
  · intro hp
    have hh := slope_counts_of_prime hp ho
    simp only [Prod.mk.injEq] at hh
    rw [hh.1, hh.2.1, hh.2.2]
    have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr (by omega)
    split_ifs <;> omega
  · contrapose!
    intro hn
    have := four_dvd_composite_sum (by omega : 1 < m) ho hs hn
    omega

theorem square_window_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ p : ℕ, n ^ 2 < p ∧ p < (n+1) ^ 2 ∧ p.Prime) ↔
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n+1) ^ 2 ∧ Odd m ∧ Squarefree m ∧
      (rootCount m (-1) + rootCount m (-2) + rootCount m 2) % 4 = 2 := by
  have hbase : 2 ≤ n ^ 2 := by nlinarith
  constructor
  · rintro ⟨p, hlo, hhi, hp⟩
    have ho := hp.odd_of_ne_two (by omega)
    exact ⟨p, hlo, hhi, ho, hp.squarefree, (prime_iff_slope_sum (by omega) ho hp.squarefree).mp hp⟩
  · rintro ⟨m, hlo, hhi, ho, hs, h⟩
    exact ⟨m, hlo, hhi, (prime_iff_slope_sum (by omega) ho hs).mpr h⟩

theorem window_parity (J : Finset ℕ)
    (hJ : ∀ m ∈ J, 2 < m ∧ Odd m ∧ Squarefree m) :
    (∑ m ∈ J, (rootCount m (-1) + rootCount m (-2) + rootCount m 2)) ≡
      2 * (J.filter Nat.Prime).card [MOD 4] := by
  have hcard : (J.filter Nat.Prime).card = ∑ m ∈ J, (if m.Prime then 1 else 0) := by simp
  rw [hcard, Finset.mul_sum]
  apply Nat.ModEq.sum
  intro m hm
  obtain ⟨hm2, ho, hs⟩ := hJ m hm
  by_cases hp : m.Prime
  · rw [ite_eq_left hp, mul_one]
    exact (prime_iff_slope_sum hm2 ho hs).mp hp
  · rw [ite_eq_right hp, mul_zero]
    exact Nat.modEq_zero_iff_dvd.mpr (four_dvd_composite_sum (by omega) ho hs hp)

/-- Counting by slope instead of by modulus makes the input three ordinary divisor counts. -/
theorem rootCount_as_divisors {m B : ℕ} (hm : 0 < m) (hB : m ≤ B) (d : ℤ) :
    rootCount m d = ((Finset.range B).filter
      (fun r : ℕ => r < m ∧ (m : ℤ) ∣ (r : ℤ) ^ 2 - d)).card := by
  have : NeZero m := ⟨hm.ne'⟩
  have cast_iff (r : ℕ) : (r : ZMod m) ^ 2 = (d : ZMod m) ↔ (m : ℤ) ∣ (r : ℤ) ^ 2 - d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_natCast, sub_eq_zero]
  let S := (Finset.range B).filter (fun r : ℕ => r < m ∧ (m : ℤ) ∣ (r : ℤ) ^ 2 - d)
  have memS (r : ℕ) : r ∈ S ↔ r < m ∧ (m : ℤ) ∣ (r : ℤ) ^ 2 - d := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.1.trans_le hB, h⟩⟩
  refine (Nat.card_congr (β := ↥S) ?_).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])
  exact {
    toFun := fun r => ⟨r.val.val, (memS _).mpr ⟨r.val.val_lt,
      (cast_iff _).mp (by simpa using r.prop)⟩⟩
    invFun := fun r => ⟨r.val, (cast_iff _).mpr ((memS _).mp r.prop).2⟩
    left_inv := fun r => Subtype.ext (ZMod.natCast_zmod_val _)
    right_inv := fun r => Subtype.ext (ZMod.val_natCast_of_lt ((memS _).mp r.prop).1) }

theorem sum_rootCount_switch (S : Finset ℕ) (B : ℕ)
    (hb : ∀ m ∈ S, 0 < m ∧ m ≤ B) (d : ℤ) :
    ∑ m ∈ S, rootCount m d = ∑ r ∈ Finset.range B,
      (S.filter (fun m => r < m ∧ (m : ℤ) ∣ (r : ℤ) ^ 2 - d)).card := by
  calc
    _ = ∑ m ∈ S, ∑ r ∈ Finset.range B,
          (if r < m ∧ (m : ℤ) ∣ (r : ℤ) ^ 2 - d then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro m hm
      simpa using rootCount_as_divisors (hb m hm).1 (hb m hm).2 d
    _ = _ := by rw [Finset.sum_comm]; simp

end LocalGoldbach.LegendreConic
