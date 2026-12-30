import Mass

/-!
Weighted divisor exchange. Starting from all divisors of W, insert a
new prime p into each divisor missing some prime of L larger than p.
These new divisors of pW remain below W and are disjoint from the old ones.
-/
namespace ReciprocalLaw
open Finset

theorem image_totient {p : ℕ} {F : Finset ℕ} (hp : 0 < p)
    (hc : ∀ D ∈ F, p.Coprime D) :
    ∑ V ∈ F.image (p * ·), V.totient = p.totient * ∑ D ∈ F, D.totient := by
  rw [sum_image (fun _ _ _ _ h => Nat.mul_left_cancel hp h), mul_sum]
  exact sum_congr rfl fun D hD => Nat.totient_mul (hc D hD)

/-- The exact weight of the divisors containing the entire factor L. -/
theorem multiples_totient {L M : ℕ} (hs : Squarefree (L * M)) :
    ∑ D ∈ (L * M).divisors with L ∣ D, D.totient = L.totient * M := by
  obtain ⟨hL, hM⟩ := mul_ne_zero_iff.mp hs.ne_zero
  have hLpos := Nat.pos_of_ne_zero hL
  have heq : (L * M).divisors.filter (L ∣ ·) = M.divisors.image (L * ·) := by
    ext D
    constructor
    · intro h
      obtain ⟨hD, E, rfl⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨E, Nat.mem_divisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left hLpos (Nat.dvd_of_mem_divisors hD), hM⟩, rfl⟩
    · intro h
      obtain ⟨E, hE, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left L (Nat.dvd_of_mem_divisors hE), hs.ne_zero⟩, dvd_mul_right L E⟩
  rw [heq, image_totient hLpos (fun E hE =>
    (Nat.coprime_of_squarefree_mul hs).coprime_dvd_right (Nat.dvd_of_mem_divisors hE)),
    Nat.sum_totient]

theorem missing_totient {W L M : ℕ} (hs : Squarefree W) (hW : W = L * M) :
    ∑ D ∈ W.divisors with ¬ L ∣ D, D.totient = W - L.totient * M := by
  subst W
  have h := sum_filter_add_sum_filter_not (L * M).divisors (L ∣ ·) Nat.totient
  rw [Nat.sum_totient, multiples_totient hs] at h
  omega

/-- A missed prime q of L supplies the room needed to insert p. -/
theorem exchange_lt {W L p D : ℕ} (hs : Squarefree W) (hL : L ∣ W)
    (hlarge : ∀ q ∈ L.primeFactors, p < q)
    (hD : D ∈ W.divisors) (hmiss : ¬ L ∣ D) : p * D < W := by
  have hdpos := Nat.pos_of_mem_divisors hD
  have hnot : ¬ L.primeFactors ⊆ D.primeFactors := by
    rw [← Nat.prod_primeFactors_dvd_iff hdpos.ne',
      Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hL)]
    exact hmiss
  obtain ⟨q, hq, hqD⟩ := not_subset.mp hnot
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hc := hprime.coprime_iff_not_dvd.mpr (fun hd =>
    hqD (Nat.mem_primeFactors.mpr ⟨hprime, hd, hdpos.ne'⟩))
  have hdvd := hc.mul_dvd_of_dvd_of_dvd ((Nat.dvd_of_mem_primeFactors hq).trans hL)
    (Nat.dvd_of_mem_divisors hD)
  exact (Nat.mul_lt_mul_of_pos_right (hlarge q hq) hdpos).trans_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hdvd)

/-- The old and new families contribute their full combined weight. -/
theorem exchange_bound {W p : ℕ} {F : Finset ℕ} (hw : W ≠ 0) (hp : p.Prime)
    (hnew : ¬ p ∣ W) (hF : F ⊆ W.divisors) (hcut : ∀ D ∈ F, p * D ≤ W) :
    W + (p - 1) * ∑ D ∈ F, D.totient ≤
      ∑ V ∈ (p * W).divisors with V ≤ W, V.totient := by
  have disj : Disjoint W.divisors (F.image (p * ·)) := by
    apply disjoint_left.mpr
    intro V hV h
    obtain ⟨D, _, rfl⟩ := mem_image.mp h
    exact hnew ((dvd_mul_right p D).trans (Nat.dvd_of_mem_divisors hV))
  have hsub : W.divisors ∪ F.image (p * ·) ⊆ (p * W).divisors.filter (· ≤ W) := by
    intro V hV
    have h0 := mul_ne_zero hp.ne_zero hw
    rcases mem_union.mp hV with h | h
    · exact mem_filter.mpr ⟨Nat.divisors_subset_of_dvd h0 (dvd_mul_left W p) h,
        Nat.le_of_dvd (Nat.pos_of_ne_zero hw) (Nat.dvd_of_mem_divisors h)⟩
    · obtain ⟨D, hD, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors (hF hD)), h0⟩, hcut D hD⟩
  have hc := hp.coprime_iff_not_dvd.mpr hnew
  refine le_trans ?_ (sum_le_sum_of_subset (f := Nat.totient) hsub)
  rw [sum_union disj, Nat.sum_totient, image_totient hp.pos
    (fun _ hD => hc.coprime_dvd_right (Nat.dvd_of_mem_divisors (hF hD))), Nat.totient_prime hp]

/-- L may be any subproduct of the prime divisors of W larger than p. -/
theorem exchange {W L M p : ℕ} (hs : Squarefree W) (hW : W = L * M)
    (hp : p.Prime) (hnew : ¬ p ∣ W) (hlarge : ∀ q ∈ L.primeFactors, p < q) :
    W + (p - 1) * (W - L.totient * M) ≤
      ∑ V ∈ (p * W).divisors with V ≤ W, V.totient := by
  have hL : L ∣ W := ⟨M, hW⟩
  rw [← missing_totient hs hW]
  apply exchange_bound hs.ne_zero hp hnew (filter_subset _ _)
  intro D hD
  obtain ⟨hd, hmiss⟩ := mem_filter.mp hD
  exact (exchange_lt hs hL hlarge hd hmiss).le

/-- Canonical choice of the large-prime part, also covering an empty product. -/
def largePart (W p : ℕ) := ∏ q ∈ W.primeFactors with p < q, q

theorem exchange_all {W p : ℕ} (hs : Squarefree W) (hp : p.Prime) (hnew : ¬ p ∣ W) :
    W + (p - 1) * (W - (largePart W p).totient * (W / largePart W p)) ≤
      ∑ V ∈ (p * W).divisors with V ≤ W, V.totient := by
  have hL : largePart W p ∣ W :=
    (prod_dvd_prod_of_subset _ W.primeFactors (fun q => q) (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd W)
  apply exchange hs (Nat.mul_div_cancel' hL).symm hp hnew
  unfold largePart
  rw [Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)]
  exact fun q hq => (mem_filter.mp hq).2

/-- Complementary divisors give the exact loss. This equality does not
require W to be squarefree. -/
theorem exchange_exact {W p : ℕ} (hp : p.Prime) (hnew : ¬ p ∣ W) :
    (∑ V ∈ (p * W).divisors with V ≤ W, V.totient) +
      (p - 1) * (∑ E ∈ W.divisors with E < p, mass W E) = p * W := by
  have hw : W ≠ 0 := fun h => hnew (h.symm ▸ dvd_zero p)
  have h0 := mul_ne_zero hp.ne_zero hw
  have hsmall : (p * W).divisors.filter (· < p) = W.divisors.filter (· < p) := by
    ext E
    constructor
    · intro h
      obtain ⟨hE, hlt⟩ := mem_filter.mp h
      have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_mem_divisors hE) hlt)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨hc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hE), hw⟩, hlt⟩
    · intro h
      obtain ⟨hE, hlt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Nat.divisors_subset_of_dvd h0 (dvd_mul_left W p) hE, hlt⟩
  have hc := hp.coprime_iff_not_dvd.mpr hnew
  have hloss : (∑ V ∈ (p * W).divisors with ¬ V ≤ W, V.totient) =
      (p - 1) * (∑ E ∈ W.divisors with E < p, mass W E) := by
    calc
      _ = ∑ E ∈ (p * W).divisors with E < p, (p * W / E).totient := by
        rw [sum_filter, sum_filter, ← Nat.sum_div_divisors (p * W)
          (fun E => if E < p then (p * W / E).totient else 0)]
        refine sum_congr rfl fun V hV => ?_
        simp only [Nat.div_div_self (Nat.dvd_of_mem_divisors hV) h0,
          Nat.div_lt_iff_lt_mul (Nat.pos_of_mem_divisors hV),
          Nat.mul_lt_mul_left hp.pos, not_le]
      _ = _ := by
        rw [hsmall, mul_sum]
        refine sum_congr rfl fun E hE => ?_
        have hdiv := Nat.dvd_of_mem_divisors (mem_filter.mp hE).1
        rw [Nat.mul_div_assoc p hdiv, Nat.totient_mul
          (hc.coprime_dvd_right (Nat.div_dvd_of_dvd hdiv)), Nat.totient_prime hp, mass]
  rw [← hloss, sum_filter_add_sum_filter_not, Nat.sum_totient]

theorem complement_split (M p : ℕ) :
    (∑ A ∈ M.divisors with p * A ≤ M, A.totient) +
      (∑ E ∈ M.divisors with E < p, mass M E) = M := by
  have h : (∑ E ∈ M.divisors with E < p, mass M E) =
      ∑ A ∈ M.divisors with ¬ p * A ≤ M, A.totient := by
    rw [sum_filter, sum_filter, ← Nat.sum_div_divisors M
      (fun E => if E < p then mass M E else 0)]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨hd, hm⟩ := Nat.mem_divisors.mp hA
    simp only [mass, Nat.div_div_self hd hm,
      Nat.div_lt_iff_lt_mul (Nat.pos_of_mem_divisors hA), not_le]
  rw [h, sum_filter_add_sum_filter_not, Nat.sum_totient]

/-- A divisor below p cannot meet the large-prime part. -/
theorem small_mass {L M p : ℕ} (hs : Squarefree (L * M))
    (hlarge : ∀ q ∈ L.primeFactors, p < q) :
    (∑ E ∈ (L * M).divisors with E < p, mass (L * M) E) =
      L.totient * ∑ E ∈ M.divisors with E < p, mass M E := by
  obtain ⟨hL, hM⟩ := mul_ne_zero_iff.mp hs.ne_zero
  have hsmall : (L * M).divisors.filter (· < p) = M.divisors.filter (· < p) := by
    ext E
    constructor
    · intro h
      obtain ⟨hE, hlt⟩ := mem_filter.mp h
      have hc : L.Coprime E := by
        apply Nat.coprime_of_dvd
        intro q hq hd
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_mem_divisors hE)
          (hlt.trans (hlarge q (Nat.mem_primeFactors.mpr ⟨hq, hd, hL⟩)))
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨hc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hE), hM⟩, hlt⟩
    · intro h
      obtain ⟨hE, hlt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Nat.divisors_subset_of_dvd hs.ne_zero (dvd_mul_left M L) hE, hlt⟩
  rw [hsmall, mul_sum]
  refine sum_congr rfl fun E hE => ?_
  have hd := Nat.dvd_of_mem_divisors (mem_filter.mp hE).1
  unfold mass
  rw [Nat.mul_div_assoc L hd, Nat.totient_mul
    ((Nat.coprime_of_squarefree_mul hs).coprime_dvd_right (Nat.div_dvd_of_dvd hd))]

/-- Exact surplus over the exchange bound. It counts the inserted divisors
that contain the whole large-prime part. -/
theorem exchange_surplus {W L M p : ℕ} (hs : Squarefree W) (hW : W = L * M)
    (hp : p.Prime) (hnew : ¬ p ∣ W) (hlarge : ∀ q ∈ L.primeFactors, p < q) :
    (∑ V ∈ (p * W).divisors with V ≤ W, V.totient) =
      W + (p - 1) * (W - L.totient * M) +
        (p - 1) * L.totient * (∑ A ∈ M.divisors with p * A ≤ M, A.totient) := by
  subst W
  have h := exchange_exact hp hnew
  rw [small_mass hs hlarge, ← mul_assoc (p - 1) L.totient] at h
  apply Nat.add_right_cancel
  refine h.trans ?_
  rw [add_assoc, ← mul_add, complement_split, mul_assoc (p - 1) L.totient M,
    add_assoc, ← mul_add, Nat.sub_add_cancel (Nat.mul_le_mul_right M (Nat.totient_le L)),
    add_comm (L * M), ← Nat.succ_mul, show (p - 1).succ = p by have := hp.pos; omega]

/-- The exchange bound is sharp precisely when the remaining factor is below p. -/
theorem exchange_sharp {W L M p : ℕ} (hs : Squarefree W) (hW : W = L * M)
    (hp : p.Prime) (hnew : ¬ p ∣ W) (hlarge : ∀ q ∈ L.primeFactors, p < q) :
    (∑ V ∈ (p * W).divisors with V ≤ W, V.totient) =
      W + (p - 1) * (W - L.totient * M) ↔ M < p := by
  rw [exchange_surplus hs hW hp hnew hlarge]
  have h0 : L * M ≠ 0 := hW ▸ hs.ne_zero
  obtain ⟨hL, hM⟩ := mul_ne_zero_iff.mp h0
  constructor
  · intro heq
    by_contra! h
    have h1 : 1 ∈ M.divisors.filter (fun A => p * A ≤ M) :=
      mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hM, by simpa using h⟩
    have hpos : 0 < ∑ A ∈ M.divisors with p * A ≤ M, A.totient :=
      (Nat.totient_pos.mpr (by decide : 0 < 1)).trans_le
        (single_le_sum (f := Nat.totient) (fun _ _ => Nat.zero_le _) h1)
    have hc := Nat.mul_pos (show 0 < p - 1 by have := hp.two_le; omega)
      (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hL))
    exact (lt_add_of_pos_right _ (Nat.mul_pos hc hpos)).ne' heq
  · intro h
    have hempty : M.divisors.filter (fun A => p * A ≤ M) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A hA
      obtain ⟨ha, hle⟩ := mem_filter.mp hA
      exact h.not_ge ((Nat.le_mul_of_pos_right p (Nat.pos_of_mem_divisors ha)).trans hle)
    rw [hempty, sum_empty, mul_zero, add_zero]

end ReciprocalLaw
