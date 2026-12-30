module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient

@[expose] public section

namespace ConjectureLab.LehmerTotient

/-- The negative answer to Lehmer's question about composite solutions. -/
def Conjecture : Prop := ∀ n : ℕ, 1 < n → n.totient ∣ n - 1 → n.Prime

def Counterexample (n : ℕ) : Prop := 1 < n ∧ n.totient ∣ n - 1 ∧ ¬n.Prime

theorem iff_no_counterexample : Conjecture ↔ ¬ ∃ n, Counterexample n := by
  constructor
  · rintro h ⟨n,hn,hd,hc⟩
    exact hc (h n hn hd)
  · intro h n hn hd
    by_contra hc
    exact h ⟨n, hn, hd, hc⟩

theorem odd {n : ℕ} (h : Counterexample n) : Odd n := by
  obtain ⟨hn,hd,hc⟩ := h
  have ne : n ≠ 2 := fun eq => hc (eq.symm ▸ Nat.prime_two)
  obtain ⟨k,hk⟩ := dvd_trans (even_iff_two_dvd.mp (Nat.totient_even (n := n) (by omega))) hd
  exact ⟨k, by omega⟩

theorem excludes_common_factor {n p : ℕ} (h : Counterexample n) (hp : p.Prime)
    (hd : p ∣ n) : ¬ p ∣ n.totient := by
  intro hphi
  have hn := h.1
  have hone := Nat.dvd_sub hd (dvd_trans hphi h.2.1)
  rw [show n - (n-1) = 1 by omega] at hone
  exact hp.not_dvd_one hone

theorem squarefree {n : ℕ} (h : Counterexample n) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  apply excludes_common_factor h hp (dvd_trans (dvd_mul_right p p) hd)
  apply dvd_trans _ (Nat.totient_dvd_of_dvd hd)
  rw [Nat.totient_mul_of_dvd (dvd_refl p)]
  exact dvd_mul_right p _

/-- Prime divisors of a candidate cannot include both p and q with q ≡ 1 mod p. -/
theorem incompatible_pair {n p q : ℕ} (h : Counterexample n)
    (hp : p.Prime) (hq : q.Prime) (dp : p ∣ n) (dq : q ∣ n) : ¬ p ∣ q-1 := by
  rw [← Nat.totient_prime hq]
  exact fun d => excludes_common_factor h hp dp (dvd_trans d (Nat.totient_dvd_of_dvd dq))

end ConjectureLab.LehmerTotient
