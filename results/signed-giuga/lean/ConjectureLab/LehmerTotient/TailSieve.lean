module

public import ConjectureLab.LehmerTotient.Separation
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! Necessary tests for the two bounded searches. None of these theorems
assume an upper bound on the prime table or the number of factors. -/

@[expose] public section

namespace ConjectureLab.LehmerTotient
open Finset

/-- Split a squarefree solution at any subset of its prime factors. -/
theorem split_factors {n k : ℕ} (h : Counterexample n) (hk : n = k*n.totient+1)
    {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ n.primeFactors \ s, p) * (∏ p ∈ s, p) =
      (k * ∏ p ∈ n.primeFactors \ s, (p-1)) * (∏ p ∈ s, (p-1)) + 1 := by
  rw [prod_sdiff hs, mul_assoc, prod_sdiff hs, Nat.prod_primeFactors_of_squarefree (squarefree h),
    ← totient_product (squarefree h)]
  exact hk

/-- At least h odd factors contribute at least h powers of two. -/
theorem tail_twos {s : Finset ℕ} {h : ℕ}
    (he : ∀ p ∈ s, 2 ∣ p-1) (hh : h ≤ s.card) :
    2^h ∣ ∏ p ∈ s, (p-1) := by
  have hd := prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p-1) he
  rw [prod_const] at hd
  exact (pow_dvd_pow 2 hh).trans hd

/-- The product T is restricted to a single residue class when A is a unit.
Every genuine tail supplies such a residue, irrespective of its factor count. -/
theorem tail_residue {s : Finset ℕ} {A B h : ℕ} (hh : h ≤ s.card)
    (he : ∀ p ∈ s, 2 ∣ p-1)
    (eq : A * (∏ p ∈ s, p) = B * (∏ p ∈ s, (p-1)) + 1) :
    A * (∏ p ∈ s, p) ≡ 1 [MOD B*2^h] := by
  obtain ⟨x,hx⟩ := tail_twos he hh
  rw [eq,hx,← mul_assoc]
  exact Nat.ModEq.modulus_mul_add

/-- A representative in [0,M) and its translates cover every solution. -/
theorem progression_covers {A M T c : ℕ} (hc : c < M) (hg : M.Coprime A)
    (ht : A*T ≡ 1 [MOD M]) (hi : A*c ≡ 1 [MOD M]) :
    ∃ j : ℕ, T = c + M*j := by
  have hm : T ≡ c [MOD M] := Nat.ModEq.cancel_left_of_coprime hg.gcd_eq_one (ht.trans hi.symm)
  have hr : T%M = c := Eq.trans hm (Nat.mod_eq_of_lt hc)
  exact ⟨T/M, by rw [← hr, Nat.mod_add_div]⟩

/-- At the join, the first factor divides the product, and its predecessor
multiplied by the remaining powers of 2 divides the totient. -/
theorem tail_join {s : Finset ℕ} {p h : ℕ} (hp : p ∈ s) (hh : h+1 ≤ s.card)
    (he : ∀ q ∈ s, 2 ∣ q-1) :
    p ∣ (∏ q ∈ s, q) ∧ (p-1)*2^h ∣ (∏ q ∈ s, (q-1)) := by
  refine ⟨dvd_prod_of_mem (fun q => q) hp, ?_⟩
  rw [← prod_erase_mul s (fun q => q-1) hp, mul_comm _ (p-1)]
  exact Nat.mul_dvd_mul_left _ (tail_twos
    (fun q hq => he q (mem_erase.mp hq).2) (by rw [card_erase_of_mem hp]; omega))

/-- In the alternate parametrization U=2^(h+1)*X, the divisor at p is halved. -/
theorem normalized_join {p X h : ℕ} (hp : 2 ∣ p-1)
    (hd : (p-1)*2^h ∣ 2^(h+1)*X) : (p-1)/2 ∣ X := by
  have hn : (p-1)*2^h = 2^(h+1)*((p-1)/2) := by
    rw [pow_succ, mul_assoc, Nat.mul_div_cancel' hp, mul_comm]
  rw [hn] at hd
  exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < 2))).mp hd

/-- Lower bound on the count from the union inequality, or upper bound on
the next prime from the count. The strict inequality includes exact ties. -/
theorem tail_count_bound {s : Finset ℕ} {A B q : ℕ} (hab : A < B) (hq : 1 < q) (hs : ∀ p ∈ s, q ≤ p)
    (eq : A * (∏ p ∈ s, p) = B * (∏ p ∈ s, (p-1)) + 1) :
    (B-A)*q < s.card*B := by
  let T := ∏ p ∈ s, p
  let U := ∏ p ∈ s, (p-1)
  have hb : q*T ≤ q*U+s.card*T := tail_union_bound hq hs
  change A*T=B*U+1 at eq
  have hi := Nat.mul_le_mul_left B hb
  rw [show B*(q*T)=B*q*T by ring,
    show B*(q*U+s.card*T)=q*(B*U)+s.card*B*T by ring] at hi
  have hlt : A*q*T = q*(B*U)+q := by rw [show A*q*T=q*(A*T) by ring, eq]; ring
  apply Nat.lt_of_mul_lt_mul_right (a := T)
  rw [Nat.sub_mul, Nat.sub_mul]
  have hle := Nat.mul_le_mul_right T (Nat.mul_le_mul_right q hab.le)
  omega

/-- Compare a window of the cheapest eligible primes to an ordered tail of
the same length. If the latter fits and crosses the target ratio, the former
must fit and cross it too, even when its entries conflict with one another. -/
theorem ordered_window {s : Finset ℕ} {p q : ℕ → ℕ} {A B N : ℕ}
    (hp : ∀ i ∈ s, 1 < p i) (hle : ∀ i ∈ s, p i ≤ q i)
    (hsize : A * (∏ i ∈ s, q i) ≤ N)
    (hcross : B * (∏ i ∈ s, (q i-1)) < A * (∏ i ∈ s, q i)) :
    A * (∏ i ∈ s, p i) ≤ N ∧
    B * (∏ i ∈ s, (p i-1)) < A * (∏ i ∈ s, p i) := by
  refine ⟨(Nat.mul_le_mul_left _ (prod_le_prod hle)).trans hsize, ?_⟩
  have h : (∏ i ∈ s, (p i-1)*q i) ≤ ∏ i ∈ s, (q i-1)*p i := by
    apply prod_le_prod
    intro i hi
    have := hle i hi
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul, mul_comm (q i)]
    omega
  rw [prod_mul_distrib,prod_mul_distrib] at h
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ i ∈ s, q i)
  rw [mul_assoc B, mul_right_comm A]
  refine (Nat.mul_le_mul_left B h).trans_lt ?_
  rw [← mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right hcross
  exact prod_pos fun i hi => Nat.lt_trans (by decide) (hp i hi)

private theorem modEq_prime_product {s : Finset ℕ} {x y : ℕ}
    (hp : ∀ p ∈ s, p.Prime) (hm : ∀ p ∈ s, x ≡ y [MOD p]) :
    x ≡ y [MOD ∏ p ∈ s, p] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p s h ih =>
    have hpr := hp p (mem_insert_self p s)
    have hps : ∀ q ∈ s, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr
      fun q hq => (Nat.coprime_primes hpr (hps q hq)).mpr (fun e => h (e.symm ▸ hq))
    rw [prod_insert h, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    exact ⟨hm p (mem_insert_self _ _), ih hps fun q hq => hm q (mem_insert_of_mem hq)⟩

/-- The independent checker uses half of the tail totient as an exponent.
For every p in the tail at least one *other* predecessor is even. -/
theorem tail_half_power {s : Finset ℕ} {x : ℕ} (hs : 2 ≤ s.card)
    (hp : ∀ p ∈ s, p.Prime) (he : ∀ p ∈ s, 2 ∣ p-1)
    (hc : ∀ p ∈ s, x.Coprime p) :
    x ^ ((∏ p ∈ s, (p-1))/2) ≡ 1 [MOD ∏ p ∈ s, p] := by
  apply modEq_prime_product hp
  intro p h
  obtain ⟨z,hz⟩ := (tail_join (h := 1) h hs he).2
  have hu : (∏ q ∈ s, (q-1))/2 = (p-1)*z := by
    rw [hz, pow_one, mul_right_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hm := Nat.ModEq.pow_totient (hc p h)
  rw [Nat.totient_prime (hp p h)] at hm
  rw [hu, pow_mul]
  simpa only [one_pow] using hm.pow z

end ConjectureLab.LehmerTotient
