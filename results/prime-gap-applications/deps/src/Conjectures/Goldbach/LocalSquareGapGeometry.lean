module
public import Mathlib

@[expose] public section
namespace LocalGoldbach.SquareGapGeometry
open Finset Filter

def consecutivePrimes (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬r.Prime

def hasPrime (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ n^2 < p ∧ p < (n+1)^2

theorem prime_ne_square {p : ℕ} (hp : p.Prime) (n : ℕ) : p ≠ n^2 := by
  have hp' : Prime p := Nat.prime_iff.mp hp
  intro he
  apply hp'.not_isSquare
  exact ⟨n, by simpa only [pow_two] using he⟩

/-- The unique consecutive prime pair covering a failed square interval. -/
theorem no_prime_iff_gap {n : ℕ} (hn : 2 ≤ n) :
    ¬hasPrime n ↔ ∃ p q : ℕ, consecutivePrimes p q ∧ p < n^2 ∧ (n+1)^2 < q := by
  classical
  constructor
  · intro hbad
    let p := Nat.findGreatest Nat.Prime (n^2)
    have hp₀ : 2 ≤ n^2 := hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    have hp : p.Prime := Nat.findGreatest_spec (P := Nat.Prime) hp₀ Nat.prime_two
    have hpl : p < n^2 :=
      lt_of_le_of_ne (Nat.findGreatest_le (P := Nat.Prime) _) (prime_ne_square hp n)
    have hq₀ : ∃ q : ℕ, n^2 < q ∧ q.Prime := by
      obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (n^2+1)
      exact ⟨q,hq,hprime⟩
    let q := Nat.find hq₀
    have hq : n^2 < q ∧ q.Prime := Nat.find_spec hq₀
    have hqr : (n+1)^2 < q := by
      by_contra! h
      exact hbad ⟨q,hq.2,hq.1,lt_of_le_of_ne h (prime_ne_square hq.2 (n+1))⟩
    refine ⟨p,q,⟨hp,hq.2,hpl.trans hq.1,?_⟩,hpl,hqr⟩
    intro r hpr hrq hr
    by_cases hn₀ : r ≤ n^2
    · exact hpr.not_ge (Nat.le_findGreatest (P := Nat.Prime) hn₀ hr)
    · exact hrq.not_ge (Nat.find_min' hq₀ ⟨lt_of_not_ge hn₀,hr⟩)
  · rintro ⟨p,q,h,hp,hq⟩ ⟨r,hr,hr₀,hr₁⟩
    exact h.2.2.2 r (hp.trans hr₀) (hr₁.trans hq) hr

theorem enclosing_gap_unique {n p q p' q' : ℕ}
    (h : consecutivePrimes p q) (h' : consecutivePrimes p' q')
    (hp : p < n^2) (hq : (n+1)^2 < q) (hp' : p' < n^2) (hq' : (n+1)^2 < q') :
    p = p' ∧ q = q' := by
  have hn : n^2 ≤ (n+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have he : p = p' := by
    apply le_antisymm
    · by_contra! hp₁
      exact h'.2.2.2 p hp₁ (hp.trans (hn.trans_lt hq')) h.1
    · by_contra! hp₁
      exact h.2.2.2 p' hp₁ (hp'.trans (hn.trans_lt hq)) h'.1
  subst p'
  refine ⟨rfl,le_antisymm ?_ ?_⟩
  · by_contra! hq₁
    exact h.2.2.2 q' h'.2.2.1 hq₁ h'.2.1
  · by_contra! hq₁
    exact h'.2.2.2 q h.2.2.1 hq₁ h.2.1

/-- The integer side lengths of all square blocks enclosed by the gap.
When the gap is consecutive, these are exactly its failed square blocks. -/
def enclosed (p q : ℕ) : Finset ℕ :=
  Ico (p.sqrt+1) q.sqrt

theorem mem_enclosed {p q n : ℕ} (hq : q.Prime) :
    n ∈ enclosed p q ↔ p < n^2 ∧ (n+1)^2 < q := by
  have hq' : (n+1)^2 ≠ q := (prime_ne_square hq (n+1)).symm
  unfold enclosed
  rw [mem_Ico]
  constructor
  · intro ⟨ha,hb⟩
    exact ⟨Nat.sqrt_lt'.mp ha, lt_of_le_of_ne (Nat.le_sqrt'.mp hb) hq'⟩
  · exact fun ⟨ha,hb⟩ => ⟨Nat.sqrt_lt'.mpr ha, Nat.le_sqrt'.mpr hb.le⟩

theorem enclosed_card (p q : ℕ) : (enclosed p q).card = q.sqrt-(p.sqrt+1) := by
  rw [enclosed,Nat.card_Ico]

def distanceToSquare (p : ℕ) : ℕ :=
  (p.sqrt+1)^2-p

def gapExcess (p q : ℕ) : ℕ :=
  q-p-(2*p.sqrt+3)

private theorem adjacent_squares (k : ℕ) : (k+2)^2 = (k+1)^2+(2*k+3) := by ring

/-- The excess of the gap over the first possible square block has to
reach past the distance of the initial prime from that block. -/
theorem enclosed_nonempty_iff {p q : ℕ} (hq : q.Prime) :
    (enclosed p q).Nonempty ↔ distanceToSquare p < gapExcess p q := by
  have hp : p < (p.sqrt+1)^2 := Nat.lt_succ_sqrt' p
  have h : (enclosed p q).Nonempty ↔ p.sqrt+1 < q.sqrt := by
    change (Ico (p.sqrt+1) q.sqrt).Nonempty ↔ _
    rw [nonempty_Ico]
  rw [h, ← Nat.succ_le_iff, Nat.le_sqrt']
  change (p.sqrt+2)^2 ≤ q ↔ _
  have hne : (p.sqrt+2)^2 ≠ q := (prime_ne_square hq (p.sqrt+2)).symm
  have hr : (p.sqrt+2)^2 ≤ q ↔ (p.sqrt+2)^2 < q := ⟨fun h => lt_of_le_of_ne h hne,le_of_lt⟩
  rw [hr,adjacent_squares]
  unfold distanceToSquare gapExcess
  omega

/-- A gap in an excess band of width `H` can miss a square only if its
two endpoints lie in strips of width `H` around the first possible block. -/
theorem narrow_gap_endpoint_strips {p q H : ℕ} (hq : q.Prime)
    (h : (enclosed p q).Nonempty) (hwidth : q-p ≤ 2*p.sqrt+3+H) :
    0 < distanceToSquare p ∧ 0 < q-(p.sqrt+2)^2 ∧
      distanceToSquare p + (q-(p.sqrt+2)^2) ≤ H := by
  have hcrit := enclosed_nonempty_iff hq |>.mp h
  have hp : p < (p.sqrt+1)^2 := Nat.lt_succ_sqrt' p
  unfold distanceToSquare gapExcess at *
  rw [adjacent_squares]
  omega

theorem eventually_hasPrime_iff_eventually_gap_alignment :
    (∀ᶠ n : ℕ in atTop, hasPrime n) ↔
      ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, consecutivePrimes p q →
        gapExcess p q ≤ distanceToSquare p := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop (N^2)] with p hp
    intro q hq
    by_contra! hc
    obtain ⟨n,hn⟩ := (enclosed_nonempty_iff hq.2.1).mpr hc
    have hL : Nat.sqrt p+1 ≤ n := (mem_Ico.mp hn).1
    have hn' : N ≤ n := by have hroot := Nat.le_sqrt'.mpr hp; omega
    obtain ⟨r,hr,hr₀,hr₁⟩ := hN n hn'
    obtain ⟨hp₀,hq₀⟩ := (mem_enclosed hq.2.1).mp hn
    exact hq.2.2.2 r (hp₀.trans hr₀) (hr₁.trans hq₀) hr
  · intro h
    obtain ⟨P,hP⟩ := eventually_atTop.mp h
    obtain ⟨s,hs,hsprime⟩ := Nat.exists_infinite_primes P
    filter_upwards [eventually_ge_atTop (max 2 s)] with n hn
    by_contra hn'
    have htwo : 2 ≤ n := (le_max_left 2 s).trans hn
    obtain ⟨p,q,hpq,hp,hq⟩ := (no_prime_iff_gap htwo).mp hn'
    have hs' : s ≤ n^2 := ((le_max_right 2 s).trans hn).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    have hsp : s ≤ p := by
      by_contra! h
      exact hpq.2.2.2 s h (hs'.trans_lt ((Nat.pow_le_pow_left (by omega : n ≤ n+1) 2).trans_lt hq)) hsprime
    have ht := hP p (hs.trans hsp) q hpq
    have hm := (mem_enclosed hpq.2.1).mpr ⟨hp,hq⟩
    exact ht.not_gt ((enclosed_nonempty_iff hpq.2.1).mp ⟨n,hm⟩)

#print axioms no_prime_iff_gap
#print axioms enclosed_nonempty_iff
#print axioms narrow_gap_endpoint_strips
#print axioms eventually_hasPrime_iff_eventually_gap_alignment
end LocalGoldbach.SquareGapGeometry
