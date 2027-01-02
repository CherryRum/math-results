module

public import ConjectureLab.Base.SquareCounts
public import ConjectureLab.Legendre.Statement

@[expose] public section

namespace ConjectureLab.Brocard

/-- Start with the pair (3,5). The pair (2,3) has only two intervening primes. -/
def Conjecture : Prop :=
  ∀ i : ℕ, 1 ≤ i → 4 ≤ primeCount (primeAt i ^ 2) (primeAt (i+1) ^ 2)

/-- A restriction to twin pairs, with no assertion that there are infinitely many. -/
def TwinCase : Prop :=
  ∀ i : ℕ, 1 ≤ i → primeAt (i+1) = primeAt i + 2 →
    4 ≤ primeCount (primeAt i ^ 2) (primeAt (i+1) ^ 2)

theorem of_wide_gap (h : Legendre.Conjecture) {i : ℕ}
    (wide : primeAt i + 4 ≤ primeAt (i+1)) :
    4 ≤ primeCount (primeAt i ^ 2) (primeAt (i+1) ^ 2) := by
  have lo : i + 2 ≤ primeAt i := Nat.add_two_le_nth_prime i
  exact rows_lower_bound wide fun k hk _ => h k (by omega)

/-- Conditional reduction. No proof of Legendre or of the twin case is assumed globally. -/
theorem iff_twinCase_of_legendre (h : Legendre.Conjecture) : Conjecture ↔ TwinCase := by
  refine ⟨fun hb i hi _ => hb i hi, ?_⟩
  intro ht i hi
  rcases primeAt_gap hi with gap | gap
  · exact ht i hi gap
  · exact of_wide_gap h gap

/-- A twin pair given by its values occurs at consecutive prime indices. -/
theorem twin_indices {p : ℕ} (hp : 3 ≤ p) (h₁ : p.Prime) (h₂ : (p+2).Prime) :
    ∃ i, 1 ≤ i ∧ primeAt i = p ∧ primeAt (i+1) = p+2 := by
  let i := p.primeCounting'
  have he : primeAt i = p := Nat.nth_count h₁
  have hi : 1 ≤ i := by
    by_contra! hz
    rw [show i = 0 by omega, primeAt, Nat.nth_prime_zero_eq_two] at he
    omega
  have ub : primeAt (i+1) ≤ p+2 :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime h₂).mpr
      (show primeAt i < p+2 by omega)
  exact ⟨i, hi, he, by have := primeAt_gap hi; omega⟩

/-- Exact compensation criterion, without assuming Legendre or infinitely many twins. -/
theorem twinCase_iff_rows : TwinCase ↔
    ∀ p : ℕ, 3 ≤ p → p.Prime → (p+2).Prime → 4 ≤ rowCount p + rowCount (p+1) := by
  constructor
  · intro h p hp h₁ h₂
    obtain ⟨i, hi, rfl, he⟩ := twin_indices hp h₁ h₂
    rw [← two_rows, ← he]
    exact h i hi he
  · intro h i hi he
    have h₂ : (primeAt i + 2).Prime := he ▸ Nat.prime_nth_prime (i+1)
    have lo : i + 2 ≤ primeAt i := Nat.add_two_le_nth_prime i
    rw [he, two_rows]
    exact h _ (by omega) (Nat.prime_nth_prime i) h₂

/-- Oppermann in both halves of one row supplies two distinct primes. -/
def BothHalves (n : ℕ) : Prop :=
  0 < primeCount (n^2) (n*(n+1)) ∧ 0 < primeCount (n*(n+1)) ((n+1)^2)

theorem two_of_bothHalves {n : ℕ} (h : BothHalves n) : 2 ≤ rowCount n := by
  obtain ⟨a,ha,ha',hpa⟩ := (primeCount_pos_iff _ _).mp h.1
  obtain ⟨b,hb,hb',hpb⟩ := (primeCount_pos_iff _ _).mp h.2
  exact Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨ha, ha'.trans (hb.trans hb')⟩, hpa⟩, b, Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨ha.trans (ha'.trans hb), hb'⟩, hpb⟩, (ha'.trans hb).ne⟩

/-- A verification through row N covers every left prime p with p+1 ≤ N,
even if the right prime lies beyond N. -/
theorem of_bothHalves_up_to {N i : ℕ} (h : ∀ n : ℕ, 2 ≤ n → n ≤ N → BothHalves n)
    (hi : 1 ≤ i) (hN : primeAt i + 1 ≤ N) :
    4 ≤ primeCount (primeAt i ^ 2) (primeAt (i+1) ^ 2) := by
  have lo : i + 2 ≤ primeAt i := Nat.add_two_le_nth_prime i
  have gap : primeAt i + 2 ≤ primeAt (i+1) := by have := primeAt_gap hi; omega
  refine le_trans ?_ (primeCount_mono le_rfl (Nat.pow_le_pow_left gap 2))
  rw [two_rows]
  exact Nat.add_le_add (two_of_bothHalves (h _ (by omega) (by omega)))
    (two_of_bothHalves (h _ (by omega) hN))

end ConjectureLab.Brocard
