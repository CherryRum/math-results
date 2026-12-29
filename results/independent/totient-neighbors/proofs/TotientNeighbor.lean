import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Finite.Basic

/-!
An elementary check on the ordinary Euler totient inequality printed just
before Theorem 2.12 on p. 906 of S. Mandal, NNTDM 31 (2025), no. 4, 899–907.
https://nntdm.net/papers/nntdm-31/NNTDM-31-4-899-907.pdf#page=8

The function here is Nat.totient. Question 6 in that paper uses a different
function, the modified totient, and is outside this file.
-/
namespace TotientNeighbor

/-- At most half of the residues modulo an even integer can be units. -/
theorem even_bound (n : ℕ) (hn : Even n) : 2 * n.totient ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m,rfl⟩ := hn.two_dvd
    by_cases hz : m = 0
    · simp [hz]
    rcases Nat.even_or_odd m with h | h
    · rw [Nat.totient_two_mul_of_even h]
      have := ih m (by omega) h
      omega
    · rw [Nat.totient_two_mul_of_odd h]
      exact Nat.mul_le_mul_left _ (Nat.totient_le m)

theorem odd_prime_bound {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    2 * (p + 1).totient ≤ p + 1 := by
  have hk := hp.eq_two_or_odd.resolve_left hne
  exact even_bound _ ⟨p / 2 + 1,by omega⟩

/-- Beyond the first two primes the strict inequality goes the other way. -/
theorem decrease {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    (p + 1).totient < p.totient := by
  have := odd_prime_bound hp (by omega)
  rw [Nat.totient_prime hp]
  omega

theorem at_three : (3 + 1 : ℕ).totient = (3 : ℕ).totient := by
  change (2 * 2 : ℕ).totient = (3 : ℕ).totient
  rw [Nat.totient_two_mul_of_even (by decide : Even (2 : ℕ)), Nat.totient_two,
      Nat.totient_prime (by decide : Nat.Prime 3)]

theorem rise_iff {p : ℕ} (hp : p.Prime) :
    p.totient < (p + 1).totient ↔ p = 2 := by
  constructor
  · intro h
    by_contra he
    have := odd_prime_bound hp he
    rw [Nat.totient_prime hp] at h
    have := hp.two_le
    omega
  · rintro rfl
    change (2 : ℕ).totient < (3 : ℕ).totient
    rw [Nat.totient_two, Nat.totient_prime (by decide : Nat.Prime 3)]
    decide

theorem equality_iff {p : ℕ} (hp : p.Prime) :
    (p + 1).totient = p.totient ↔ p = 3 := by
  constructor
  · intro h
    have hne : p ≠ 2 := fun e => ((rise_iff hp).mpr e).ne h.symm
    have hle : p ≤ 3 := le_of_not_gt fun g => (decrease hp g).ne h
    have := hp.two_le
    omega
  · rintro rfl
    exact at_three

theorem only_two : {p : ℕ | p.Prime ∧ p.totient < (p + 1).totient} = {2} := by
  ext p
  exact ⟨fun h => (rise_iff h.1).mp h.2, fun h => by
    change p = 2 at h
    subst p
    exact ⟨Nat.prime_two, (rise_iff Nat.prime_two).mpr rfl⟩⟩

theorem not_infinite :
    ¬ {p : ℕ | p.Prime ∧ p.totient < (p + 1).totient}.Infinite := by
  rw [only_two]
  exact (Set.finite_singleton 2).not_infinite

end TotientNeighbor

#print axioms TotientNeighbor.even_bound
#print axioms TotientNeighbor.decrease
#print axioms TotientNeighbor.at_three
#print axioms TotientNeighbor.rise_iff
#print axioms TotientNeighbor.equality_iff
#print axioms TotientNeighbor.only_two
#print axioms TotientNeighbor.not_infinite
