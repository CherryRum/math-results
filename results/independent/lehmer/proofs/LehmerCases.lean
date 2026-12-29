import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Factorial

/-!
Lehmer bounds with two applications to Left to Solve reduction steps.
The sections below reproduce the corresponding ConjectureLab/LehmerTotient sources
with the module headers combined. The final section matches the targets.
No assertion about the unrestricted Lehmer problem is made.
-/

/- Statement.lean -/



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

/- Structure.lean -/



namespace ConjectureLab.LehmerTotient
open Finset

/-- A composite solution must have an integral quotient strictly greater than one. -/
theorem exists_index {n : ℕ} (h : Counterexample n) :
    ∃ k : ℕ, 2 ≤ k ∧ n = k * n.totient + 1 := by
  obtain ⟨hn, ⟨k, hk⟩, hc⟩ := h
  rw [mul_comm] at hk
  refine ⟨k, ?_, by omega⟩
  by_contra! hl
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp only [zero_mul] at hk
    omega
  · rw [one_mul] at hk
    exact hc ((Nat.totient_eq_iff_prime (by omega : 0 < n)).mp hk.symm)

/-- Euler's product formula simplifies for a squarefree number. -/
theorem totient_product {n : ℕ} (hs : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]

/-- If 3 is present, every other prime contributes 1 to the totient modulo 3. -/
theorem index_mod_three {n k : ℕ} (h : Counterexample n) (d : 3 ∣ n)
    (hk : n = k * n.totient + 1) : k % 3 = 1 := by
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, d, (squarefree h).ne_zero⟩
  have ht : n.totient ≡ 2 [MOD 3] := by
    rw [totient_product (squarefree h)]
    refine Nat.prod_modEq_single (f := fun p : ℕ => p - 1) (a := 3) (fun hn => (hn hm).elim) ?_
    intro p hp hne
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hnot : ¬ 3 ∣ p := fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp hd).symm
    have hi := incompatible_pair h Nat.prime_three hprime d (Nat.dvd_of_mem_primeFactors hp)
    change (p - 1) % 3 = 1 % 3
    omega
  have hz := Nat.modEq_zero_iff_dvd.mpr d
  conv_lhs at hz => rw [hk]
  have he := ((Nat.ModEq.refl k).mul ht).add (Nat.ModEq.refl 1)
  have he' : k * 2 + 1 ≡ 0 [MOD 3] := he.symm.trans hz
  change (k * 2 + 1) % 3 = 0 % 3 at he'
  omega

end ConjectureLab.LehmerTotient

/- Completion.lean -/


/-! Excluding the final two factors with a bound on their sum modulo b-a. -/


namespace ConjectureLab.LehmerTotient
open Finset

/-- With one factor left, its predecessor is determined by the prefix. -/
theorem last_factor {a b q : ℕ} (hq : 1 < q) (he : a*q = b*(q-1)+1) :
    (b-a)*(q-1) = a-1 := by
  have hm := congrArg (a * ·) (Nat.sub_add_cancel (by omega : 1 ≤ q))
  rw [Nat.mul_add, mul_one] at hm
  rw [Nat.sub_mul]
  omega

/-- An alternative for the final two primes. The difference b-a must be
nonzero for the reverse implication. Use integers to avoid truncated subtraction. -/
theorem two_factor_iff {a b : ℤ} (h : a < b) (q t : ℤ) :
    a*q*t = b*(q-1)*(t-1)+1 ↔
      ((b-a)*q-b)*((b-a)*t-b) = a*b-(b-a) := by
  have hid : ((b-a)*q-b)*((b-a)*t-b) - (a*b-(b-a)) =
      (b-a) * (b*(q-1)*(t-1)+1 - a*q*t) := by ring
  conv_rhs =>
    rw [← sub_eq_zero, hid, mul_eq_zero, or_iff_right (sub_ne_zero.mpr h.ne'),
      sub_eq_zero, eq_comm]

/-- The sum of the last two factors determines an inverse of b modulo b-a. -/
theorem pair_sum {a b q t : ℕ} (hab : a < b) (hq : 1 < q) (ht : 1 < t)
    (he : a*q*t = b*(q-1)*(t-1)+1) :
    b*(q+t-1) = (b-a)*q*t+1 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at he
  rw [Nat.add_sub_cancel_left, show 1+u+(1+v)-1 = 1+u+v by omega]
  have aux : (a+d)*(1+u+v) + (a+d)*u*v =
      d*(1+u)*(1+v) + a*(1+u)*(1+v) := by ring
  omega

/-- The modular inverse is an untrusted hint. The caller checks the congruence
before using it, so even a failed Euclidean computation cannot exclude a pair. -/
def inverseHint (m x : ℕ) : ℕ → ℕ
  | 0 => 0
  | f+1 => if x ≤ 1 then x else m - m * inverseHint x (m%x) f / x

private theorem inverse_le_sum {b d w q t : ℕ} (h : b*(q+t-1) = d*q*t+1)
    (hw : b*w ≡ 1 [MOD d]) : w%d ≤ q+t-1 := by
  have hs : b*(q+t-1) ≡ 1 [MOD d] := by
    rw [h, mul_assoc, Nat.ModEq]
    simp
  have hm : w ≡ q+t-1 [MOD d] := calc
    w = 1 * w := (one_mul _).symm
    _ ≡ b*(q+t-1)*w [MOD d] := hs.symm.mul_right w
    _ = b*w*(q+t-1) := mul_right_comm _ _ _
    _ ≡ 1*(q+t-1) [MOD d] := hw.mul_right _
    _ = q+t-1 := one_mul _
  exact le_trans (le_of_eq hm) (Nat.mod_le _ _)

/-- For q ≤ t, an inverse w in the least nonnegative residue class is
at most q+t-1 ≤ 2t. The resulting linear inequality is monotone in q. -/
theorem pair_window {b d w q t : ℕ} (hb : 2 ≤ b) (hq : 1 < q) (hqt : q ≤ t)
    (hs : b*(q+t-1) = d*q*t+1) (hp : 0 < w) (hw : w ≤ q+t-1) :
    b < d*q ∧ (d*w-2*b)*q < b*w := by
  have split : b*q + b*t = d*q*t+1+b := by
    have hx := congrArg (b * ·) (Nat.sub_add_cancel (show 1 ≤ q+t by omega))
    rw [Nat.mul_add, mul_one, hs, Nat.mul_add] at hx
    exact hx.symm
  have hlt : b < d*q := by
    have hm := Nat.mul_le_mul_left b (show 2 ≤ q by omega)
    apply Nat.lt_of_mul_lt_mul_right (a := t)
    omega
  have hh : (d*q-b)*t < b*q := by
    rw [Nat.sub_mul]
    have := Nat.mul_pos (by omega : 0 < b) (by omega : 0 < q)
    omega
  have he : (d*q-b)*w < 2*b*q := calc
    _ ≤ (d*q-b)*(2*t) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*((d*q-b)*t) := by ring
    _ < 2*(b*q) := Nat.mul_lt_mul_of_pos_left hh (by decide)
    _ = _ := (mul_assoc _ _ _).symm
  rw [Nat.sub_mul, mul_right_comm d] at he
  rw [Nat.sub_mul]
  have := Nat.mul_pos (by omega : 0 < b) hp
  exact ⟨hlt, by omega⟩

/-- Test the possible smaller factors in the window. A nonpositive slope
merely prevents this test from certifying an exclusion. -/
def scanPair (a b d w start : ℕ) : ℕ → Bool
  | 0 => true
  | f+1 =>
    if b*w ≤ (d*w-2*b)*start then false
    else (a*start-1) % (d*start-b) == 0 || scanPair a b d w (start+1) f

private theorem scanPair_hit (fuel : ℕ) {a b d w start q : ℕ}
    (hl : start ≤ q) (hu : (d*w-2*b)*q < b*w) (hd : d*q-b ∣ a*q-1) :
    scanPair a b d w start fuel = true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ f ih =>
    have hlt := (Nat.mul_le_mul_left (d*w-2*b) hl).trans_lt hu
    rw [scanPair, ite_eq_right hlt.not_ge, Bool.or_eq_true]
    rcases hl.eq_or_lt with rfl | hr
    · exact Or.inl (beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hd))
    · exact Or.inr (ih hr)

/-- Return false only when no ordered pair q ≤ t of integers > 1 can work.
The first budget bounds the Euclidean algorithm, the second the enumeration. -/
def pairPossible (a b : ℕ) : Bool :=
  if a.gcd b != 1 then false
  else
    let d := b-a
    let w := inverseHint d (b%d) 64 % d
    if 0 < w ∧ b*w % d = 1 then scanPair a b d w (b/d+1) 1800
    else true

theorem pairPossible_of_solution {a b q t : ℕ} (hab : a < b) (hb : 2 ≤ b)
    (hq : 1 < q) (hqt : q ≤ t) (he : a*q*t = b*(q-1)*(t-1)+1) :
    pairPossible a b = true := by
  have hc : (a*q*t).Coprime (b*(q-1)*(t-1)) := by
    rw [he, Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  have hg : a.Coprime b :=
    (hc.of_dvd_left ((dvd_mul_right a q).trans (dvd_mul_right _ t))).of_dvd_right
      ((dvd_mul_right b (q-1)).trans (dvd_mul_right _ (t-1)))
  let d := b-a
  let w := inverseHint d (b%d) 64 % d
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have hs := pair_sum hab hq (by omega : 1 < t) he
  unfold pairPossible
  simp only [hg.gcd_eq_one, bne_self_eq_false, Bool.false_eq_true, ite_false]
  by_cases hw : 0 < w ∧ b*w % d = 1
  · rw [ite_eq_left hw]
    have hm : b*w ≡ 1 [MOD d] := by
      have h1 := Nat.mod_lt (b*w) hd
      rw [hw.2] at h1
      exact hw.2.trans (Nat.mod_eq_of_lt h1).symm
    have hs' : w%d ≤ q+t-1 := inverse_le_sum hs hm
    rw [Nat.mod_eq_of_lt (show w < d from Nat.mod_lt _ hd)] at hs'
    have ⟨lb, ub⟩ := pair_window hb hq hqt hs hw.1 hs'
    refine scanPair_hit (q := q) _ ((Nat.div_lt_iff_lt_mul hd).mpr ?_) ub ?_
    · rw [mul_comm]
      exact lb
    · have heq : d*q-b = b*(q-1)-a*q := by
        unfold d
        rw [Nat.sub_mul, Nat.mul_sub, mul_one]
        omega
      exact ⟨t-1, by rw [heq, last_factor (by omega : 1 < t) he]⟩
  · rw [ite_eq_right hw]

/-- The search budget is an upper bound on the number of remaining primes.
Keep the one-factor possibility even when the budget is two. -/
def tailPossible (a b : ℕ) : Bool :=
  (a-1) % (b-a) == 0 || pairPossible a b

theorem tailPossible_of_solution {s : Finset ℕ} {a b : ℕ} (hab : a < b) (hb : 2 ≤ b)
    (hs : ∀ q ∈ s, 1 < q) (hr : s.card ≤ 2)
    (he : a * (∏ q ∈ s, q) = b * (∏ q ∈ s, (q-1)) + 1) :
    tailPossible a b = true := by
  rw [tailPossible, Bool.or_eq_true]
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h | h | h
  · rw [card_eq_zero.mp h, prod_empty, prod_empty, mul_one, mul_one] at he
    omega
  · obtain ⟨q, rfl⟩ := card_eq_one.mp h
    simp only [prod_singleton] at he
    exact Or.inl (beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp
      ⟨q-1, (last_factor (hs q (mem_singleton_self q)) he).symm⟩))
  · right
    obtain ⟨q, t, hne, rfl⟩ := card_eq_two.mp h
    rw [prod_pair hne, prod_pair hne] at he
    rcases le_total q t with hqt | htq
    · rw [← mul_assoc, ← mul_assoc] at he
      exact pairPossible_of_solution hab hb (hs q (by simp)) hqt he
    · rw [mul_comm q t, mul_comm (q-1) (t-1), ← mul_assoc, ← mul_assoc] at he
      exact pairPossible_of_solution hab hb (hs t (by simp)) htq he

end ConjectureLab.LehmerTotient

/- Search.lean -/


/-!
A one-sided search for completions of a partial prime factorization.
The kernel only needs to check integer arithmetic. A `true` result is inconclusive.
-/


namespace ConjectureLab.LehmerTotient
open Finset

/-- If at most `r` factors remain, each at least `p`, the ratio contributed by
them is at most (p/(p-1))^r. This form avoids division and rounding. -/
theorem ratio_bound {s : Finset ℕ} {p r : ℕ}
    (hs : ∀ q ∈ s, p ≤ q) (hr : s.card ≤ r) :
    (∏ q ∈ s, q) * (p-1)^r ≤ (∏ q ∈ s, (q-1)) * p^r := by
  have h : (∏ q ∈ s, q * (p-1)) ≤ ∏ q ∈ s, (q-1) * p := by
    apply prod_le_prod
    intro q hq
    have := hs q hq
    rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul]
    omega
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.sub_le p 1) m)

/-- A cheap necessary test. Keeping some composites cannot exclude a solution. -/
def eligible (p : ℕ) : Bool :=
  if p ≤ 23 then decide p.Prime else p.gcd (Nat.factorial 23) == 1

theorem eligible_of_prime {p : ℕ} (hp : p.Prime) : eligible p = true := by
  unfold eligible
  split
  · exact decide_eq_true hp
  · exact beq_iff_eq.mpr (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one

/-- Skip at most `t` consecutive integers rejected by the sieve. -/
def advance (p : ℕ) : ℕ → ℕ
  | 0 => p
  | t+1 => if eligible p then p else advance (p+1) t

private theorem advance_spec (p t : ℕ) :
    p ≤ advance p t ∧ ∀ q : ℕ, q.Prime → p ≤ q → advance p t ≤ q := by
  induction t generalizing p with
  | zero => exact ⟨le_rfl, fun _ _ h => h⟩
  | succ t ih =>
    rw [advance]
    split
    · exact ⟨le_rfl, fun _ _ h => h⟩
    · rename_i h
      refine ⟨(Nat.le_succ p).trans (ih (p+1)).1, ?_⟩
      intro q hq hl
      have : p ≠ q := fun e => h (e.symm ▸ eligible_of_prime hq)
      exact (ih (p+1)).2 q hq (by omega)

/-- `a` is the product of selected primes. `b` is the product of their
predecessors times either the exact index (`fixed`) or a lower bound.
With no size limit, we can still select up to `r` primes starting at `p`.
With a limit, we require exactly `r` more factors. Running out of fuel
*always* returns true, so a timeout cannot certify an exclusion. -/
def possibleIn (keep : ℕ → Bool) (fixed : Bool) (limit : Option ℕ) (fuel p r a b : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | f+1 =>
    if limit.any (· < a * p^r) then false
    else if b ≤ a then !fixed || a == b+1
    else if a * p^r ≤ b * (p-1)^r then false
    else if fixed && r == 1 then (a-1) % (b-a) == 0
    else if fixed && r == 2 then tailPossible a b
    else (eligible p && a.gcd (p-1) == 1 && (r != 4 || keep p) &&
          possibleIn keep fixed limit f (advance (p+1) 16) (r-1) (a*p) (b*(p-1))) ||
         possibleIn keep fixed limit f (advance (p+1) 16) r a b

/-- No restriction on which prime may be taken with four slots remaining. -/
def possible := possibleIn (fun _ => true)

/-- Every surviving path visits the take-branch at budget four at most once.
Thus it survives in any slice accepting the prime taken there. Paths ending
earlier give an arbitrary witness. There is no assumption on the partition. -/
theorem possible_has_slice {fixed : Bool} {limit : Option ℕ} {fuel p r a b : ℕ}
    (hit : possible fixed limit fuel p r a b = true) :
    ∃ w : ℕ, ∀ keep : ℕ → Bool, (4 ≤ r → keep w = true) →
      possibleIn keep fixed limit fuel p r a b = true := by
  unfold possible at hit
  induction fuel generalizing p r a b with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ f ih =>
    rw [possibleIn] at hit
    simp only [possibleIn]
    split at hit <;> rename_i hsize
    · contradiction
    simp only [ite_eq_right hsize]
    split at hit <;> rename_i hprefix
    · exact ⟨0, fun _ _ => by rw [ite_eq_left hprefix]; exact hit⟩
    simp only [ite_eq_right hprefix]
    split at hit <;> rename_i hbound
    · contradiction
    simp only [ite_eq_right hbound]
    split at hit <;> rename_i hlast
    · exact ⟨0, fun _ _ => by rw [ite_eq_left hlast]; exact hit⟩
    simp only [ite_eq_right hlast]
    split at hit <;> rename_i hpair
    · exact ⟨0, fun _ _ => by rw [ite_eq_left hpair]; exact hit⟩
    simp only [ite_eq_right hpair]
    rw [Bool.or_eq_true] at hit
    rcases hit with htake | hskip
    · obtain ⟨h, htake⟩ := (Bool.and_eq_true _ _).mp htake
      obtain ⟨h, _⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨w, hw⟩ := ih htake
      by_cases hr : r = 4
      · refine ⟨p, fun keep hk => ?_⟩
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
        exact Or.inl ⟨⟨h, by simp [hk (by omega)]⟩, hw keep (by omega)⟩
      · refine ⟨w, fun keep hk => ?_⟩
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
        exact Or.inl ⟨⟨h, by simp [hr]⟩, hw keep (fun hle => hk (by omega))⟩
    · obtain ⟨w, hw⟩ := ih hskip
      exact ⟨w, fun keep hk => (Bool.or_eq_true _ _).mpr (Or.inr (hw keep hk))⟩

private theorem must_cross {s : Finset ℕ} {a b p r : ℕ} (hp : 1 < p)
    (hs : ∀ q ∈ s, p ≤ q) (hr : s.card ≤ r)
    (h : b * (∏ q ∈ s, (q-1)) < a * (∏ q ∈ s, q)) :
    b * (p-1)^r < a * p^r := by
  have h₁ := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (n := r) (by omega : 0 < p-1))
  have h₂ := Nat.mul_le_mul_left a (ratio_bound hs hr)
  rw [← mul_assoc, ← mul_assoc] at h₂
  have ht := h₁.trans_le h₂
  rw [mul_right_comm b, mul_right_comm a] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

private theorem prefix_lt {s : Finset ℕ} {a c : ℕ} (hc : 2 ≤ c) (hne : s.Nonempty)
    (hs : ∀ q ∈ s, 1 < q)
    (he : a * (∏ q ∈ s, q) = c * (∏ q ∈ s, (q-1)) + 1) : a < c := by
  have hlt : (∏ q ∈ s, (q-1)) < ∏ q ∈ s, q := by
    apply prod_lt_prod_of_nonempty₀ _ _ hne <;> intro q hq <;> have := hs q hq <;> omega
  by_contra! ha
  have hm := Nat.mul_le_mul ha (Nat.succ_le_of_lt hlt)
  rw [Nat.mul_succ] at hm
  omega

/-- Soundness for an arbitrary set of remaining primes. `c` carries the true
index times the product of predecessors, even when the search only knows `b`. -/
theorem possible_of_solution (fixed : Bool) (limit : Option ℕ) (fuel : ℕ) {s : Finset ℕ} {p r a b c : ℕ}
    (hp : 1 < p) (hr : s.card ≤ r) (hs : ∀ q ∈ s, q.Prime ∧ p ≤ q)
    (hc : 2 ≤ c) (hb : b ≤ c) (hf : fixed = true → b = c)
    (hl : ∀ N ∈ limit, s.card = r ∧ a * (∏ q ∈ s, q) ≤ N)
    (he : a * (∏ q ∈ s, q) = c * (∏ q ∈ s, (q-1)) + 1) :
    possible fixed limit fuel p r a b = true := by
  unfold possible
  induction fuel generalizing s p r a b c with
  | zero => rfl
  | succ f ih =>
    have size : limit.any (· < a * p^r) = false := by
      cases limit with
      | none => rfl
      | some N =>
        obtain ⟨hcard, hN⟩ := hl N (by simp)
        have low : (∏ _q ∈ s, p) ≤ ∏ q ∈ s, q := prod_le_prod fun q hq => (hs q hq).2
        rw [prod_const, hcard] at low
        have := (Nat.mul_le_mul_left a low).trans hN
        simp [not_lt.mpr this]
    rw [possibleIn, size, ite_eq_right (by decide : ¬false = true)]
    split
    · cases fixed with
      | false => rfl
      | true =>
        have := hf rfl
        rcases s.eq_empty_or_nonempty with rfl | hne
        · simp only [prod_empty, mul_one] at he
          simp [he, this]
        · have := prefix_lt hc hne (fun q hq => (hs q hq).1.one_lt) he
          omega
    have bound := must_cross (a := a) (b := b) hp (fun q hq => (hs q hq).2) hr
      ((Nat.mul_le_mul_right _ hb).trans_lt (by rw [he]; exact Nat.lt_succ_self _))
    rw [ite_eq_right (not_le.mpr bound)]
    split
    · rename_i hlast
      obtain ⟨fix, hr1⟩ := (Bool.and_eq_true _ _).mp hlast
      have hbc := hf fix
      have hr' : r = 1 := beq_iff_eq.mp hr1
      have hcard : s.card = 1 := by
        by_contra hne
        have hs0 := card_eq_zero.mp (show s.card = 0 by omega)
        rw [hs0, prod_empty, prod_empty, mul_one, mul_one] at he
        omega
      obtain ⟨q, rfl⟩ := card_eq_one.mp hcard
      simp only [prod_singleton] at he
      have hq := (hs q (mem_singleton_self q)).1.one_lt
      exact beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp
        ⟨q-1, by rw [hbc, last_factor hq he]⟩)
    split
    · rename_i hpair
      obtain ⟨fix, hr2⟩ := (Bool.and_eq_true _ _).mp hpair
      have hbc := hf fix
      have hr' : r = 2 := beq_iff_eq.mp hr2
      exact tailPossible_of_solution (s := s) (by omega) (by omega)
        (fun q hq => (hs q hq).1.one_lt) (by omega) (by rw [hbc]; exact he)
    rw [Bool.or_eq_true]
    obtain ⟨step, next_le⟩ := advance_spec (p+1) 16
    have hnext : 1 < advance (p+1) 16 := by omega
    by_cases hm : p ∈ s
    · left
      have hcop : (a * ∏ q ∈ s, q).Coprime (c * ∏ q ∈ s, (q-1)) := by
        rw [he, Nat.coprime_self_add_left]
        exact Nat.coprime_one_left _
      have hg : a.Coprime (p-1) :=
        (hcop.of_dvd_left (dvd_mul_right a _)).of_dvd_right
          (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q : ℕ => q-1) hm) c)
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨⟨eligible_of_prime (hs p hm).1, beq_iff_eq.mpr hg.gcd_eq_one⟩, by simp⟩,
        ih (s := s.erase p) (c := c*(p-1)) hnext ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · rw [card_erase_of_mem hm]
        omega
      · intro q hq
        obtain ⟨hne, hmem⟩ := mem_erase.mp hq
        obtain ⟨hq, hle⟩ := hs q hmem
        exact ⟨hq, next_le q hq (by omega)⟩
      · exact hc.trans (Nat.le_mul_of_pos_right c (by omega))
      · exact Nat.mul_le_mul_right _ hb
      · intro ht
        rw [hf ht]
      · intro N hN
        obtain ⟨hcard, hsize⟩ := hl N hN
        rw [card_erase_of_mem hm, hcard, mul_assoc, mul_prod_erase _ (fun q : ℕ => q) hm]
        exact ⟨rfl, hsize⟩
      · rw [mul_assoc, mul_assoc c, mul_prod_erase _ (fun q : ℕ => q) hm,
          mul_prod_erase _ (fun q : ℕ => q-1) hm]
        exact he
    · right
      refine ih (s := s) hnext hr ?_ hc hb hf hl he
      intro q hq
      obtain ⟨pr, hle⟩ := hs q hq
      have : q ≠ p := fun e => hm (e ▸ hq)
      exact ⟨pr, next_le q pr (by omega)⟩

end ConjectureLab.LehmerTotient

/- IndexTwo.lean -/


/-! Kernel certificates for index two with at most fourteen distinct prime
factors. Each part selects the candidate taken with four slots remaining.
The boundaries balance the work and have no number-theoretic significance. -/


namespace ConjectureLab.LehmerTotient

private def bucket (p : ℕ) : ℕ :=
  if p < 130 then 0
  else if p < 173 then 1
  else if p = 173 then 2
  else if p < 199 then 3
  else if p < 257 then 4
  else if p < 350 then 5
  else 6

private def checkBucket (i : ℕ) : Bool :=
  possibleIn (fun p => bucket p == i) true none 14000 5 14 1 2

-- Keep the memory cost of kernel reduction local to one part at a time.
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private theorem part0 : checkBucket 0 = false := by decide +kernel
private theorem part1 : checkBucket 1 = false := by decide +kernel
private theorem part2 : checkBucket 2 = false := by decide +kernel
private theorem part3 : checkBucket 3 = false := by decide +kernel
private theorem part4 : checkBucket 4 = false := by decide +kernel
private theorem part5 : checkBucket 5 = false := by decide +kernel
private theorem part6 : checkBucket 6 = false := by decide +kernel

private theorem checked (p : ℕ) : checkBucket (bucket p) = false := by
  unfold bucket
  split_ifs
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6

theorem index_two_check : possible true none 14000 5 14 1 2 = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨p, hp⟩ := possible_has_slice hit
  have h : checkBucket (bucket p) = true := hp (fun q => bucket q == bucket p) (by simp)
  rw [checked] at h
  exact Bool.false_ne_true h

end ConjectureLab.LehmerTotient

/- Bounds.lean -/



namespace ConjectureLab.LehmerTotient

/-- A negative search certificate rules out all counterexamples in the given
branch, with no upper bound on the number itself or on its largest prime. -/
theorem card_gt_of_certificate {n k p r b fuel : ℕ} {fixed : Bool}
    (h : Counterexample n) (hk : 2 ≤ k) (he : n = k * n.totient + 1)
    (hp : 1 < p) (hs : ∀ q ∈ n.primeFactors, p ≤ q)
    (hb : b ≤ k) (hf : fixed = true → b = k)
    (cert : possible fixed none fuel p r 1 b = false) : r < n.primeFactors.card := by
  by_contra! hr
  have eq : 1 * (∏ q ∈ n.primeFactors, q) = k * (∏ q ∈ n.primeFactors, (q-1)) + 1 := by
    rw [one_mul, Nat.prod_primeFactors_of_squarefree (squarefree h),
      ← totient_product (squarefree h)]
    exact he
  have hit := possible_of_solution fixed none fuel hp hr
    (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, hs q hq⟩) hk hb hf (by simp) eq
  rw [cert] at hit
  contradiction

private theorem odd_factors {n : ℕ} (h : Counterexample n) :
    ∀ q ∈ n.primeFactors, 3 ≤ q := by
  intro q hq
  have := (Nat.prime_of_mem_primeFactors hq).two_le
  have hne : q ≠ 2 := fun e => (odd h).not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hq)
  omega

private theorem factors_ge_five {n : ℕ} (h : Counterexample n) (hd : ¬ 3 ∣ n) :
    ∀ q ∈ n.primeFactors, 5 ≤ q := by
  intro q hq
  have := odd_factors h q hq
  have hne : q ≠ 3 := fun e => hd (e ▸ Nat.dvd_of_mem_primeFactors hq)
  have hodd := (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd
  omega

-- Each computation is reduced by the Lean kernel, including the prime sieve.
private theorem index_four_check : possible false none 50 3 30 1 4 = false := by decide +kernel

private theorem index_three_check : possible false none 50 5 30 1 3 = false := by decide +kernel

theorem thirty_one_le_of_three_dvd {n : ℕ} (h : Counterexample n) (hd : 3 ∣ n) :
    31 ≤ n.primeFactors.card := by
  obtain ⟨k, hk, he⟩ := exists_index h
  have := index_mod_three h hd he
  exact card_gt_of_certificate h hk he (by decide) (odd_factors h) (by omega)
    (by simp) index_four_check

theorem thirty_one_le_of_large_index {n k : ℕ} (h : Counterexample n)
    (hk : 3 ≤ k) (he : n = k * n.totient + 1) : 31 ≤ n.primeFactors.card := by
  by_cases hd : 3 ∣ n
  · exact thirty_one_le_of_three_dvd h hd
  exact card_gt_of_certificate h (by omega) he (by decide) (factors_ge_five h hd) hk
    (by simp) index_three_check

/-- The classical fifteen-prime-factor bound, checked here by a finite search. -/
theorem fifteen_le_card {n : ℕ} (h : Counterexample n) : 15 ≤ n.primeFactors.card := by
  obtain ⟨k, hk, he⟩ := exists_index h
  by_cases hd : 3 ∣ n
  · exact le_trans (by decide : 15 ≤ 31) (thirty_one_le_of_three_dvd h hd)
  rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hlarge
  · exact card_gt_of_certificate h hk he (by decide) (factors_ge_five h hd)
      le_rfl (fun _ => rfl) index_two_check
  · exact le_trans (by decide : 15 ≤ 31) (thirty_one_le_of_large_index h hlarge he)

/-- The original primality implication, restricted by the number of distinct prime factors. -/
theorem prime_of_card_le_fourteen {n : ℕ} (hn : 1 < n) (hd : n.totient ∣ n-1)
    (hr : n.primeFactors.card ≤ 14) : n.Prime := by
  by_contra hc
  have := fifteen_le_card (n := n) ⟨hn, hd, hc⟩
  omega

open Finset

-- At most three odd primes are below 11.
private theorem card_le_thirty {n : ℕ} (h : Counterexample n) (hn : n ≤ 10^26) :
    n.primeFactors.card ≤ 30 := by
  by_contra! hcard
  let small := (Ico 3 11).filter Nat.Prime
  let s := n.primeFactors \ small
  have hl : 28 ≤ s.card := by
    apply le_trans _ (le_card_sdiff _ _)
    rw [show small.card = 3 by decide]
    omega
  have size : (∏ _q ∈ s, 11) ≤ ∏ q ∈ s, q := by
    apply prod_le_prod
    intro q hq
    obtain ⟨hm, hout⟩ := mem_sdiff.mp hq
    by_contra! hlt
    exact hout (mem_filter.mpr ⟨mem_Ico.mpr ⟨odd_factors h q hm, hlt⟩,
      Nat.prime_of_mem_primeFactors hm⟩)
  rw [prod_const] at size
  have hdiv : (∏ q ∈ s, q) ∣ n :=
    (prod_dvd_prod_of_subset _ _ _ sdiff_subset).trans (Nat.prod_primeFactors_dvd n)
  have hle := (Nat.pow_le_pow_right (by decide : 0 < 11) hl).trans
    (size.trans (Nat.le_of_dvd (by have := h.1; omega) hdiv))
  exact (by decide : ¬ 11^28 ≤ (10:ℕ)^26) (hle.trans hn)

-- Split the fifteen-factor computation at its twelfth prime to limit memory.
private def sizePart (keep : ℕ → Bool) : Bool :=
  possibleIn keep true (some (10^26)) 200 5 15 1 2

section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 6000000

private theorem smallPart : sizePart (fun p => p < 179) = false := by decide +kernel
private theorem middlePart : sizePart (fun p => 179 ≤ p ∧ p < 223) = false := by decide +kernel
private theorem largePart : sizePart (fun p => 223 ≤ p) = false := by decide +kernel

private theorem higher_check : ∀ r ∈ Icc 16 30,
    possible true (some (10^26)) 200 5 r 1 2 = false := by decide +kernel
end

private theorem size_check (r : ℕ) (hr : r ∈ Icc 15 30) :
    possible true (some (10^26)) 200 5 r 1 2 = false := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hr
  rcases hl.eq_or_lt with rfl | hlt
  · apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨p, hp⟩ := possible_has_slice hit
    by_cases h₁ : p < 179
    · exact Bool.false_ne_true (smallPart.symm.trans (hp _ (by simp [h₁])))
    by_cases h₂ : p < 223
    · exact Bool.false_ne_true (middlePart.symm.trans (hp _ (by simp [h₂]; omega)))
    · exact Bool.false_ne_true (largePart.symm.trans (hp _ (by simp; omega)))
  · exact higher_check r (mem_Icc.mpr ⟨hlt, hu⟩)

/-- A numerical lower bound, including the endpoint in the exclusion. -/
theorem ten_pow_26_lt {n : ℕ} (h : Counterexample n) : 10^26 < n := by
  by_contra! hn
  have hr := card_le_thirty h hn
  have hd : ¬ 3 ∣ n := fun d => (by have := thirty_one_le_of_three_dvd h d; omega)
  obtain ⟨k, hk, he⟩ := exists_index h
  have htwo : k = 2 := by
    by_contra hne
    have := thirty_one_le_of_large_index h (by omega) he
    omega
  subst k
  have hs := Nat.prod_primeFactors_of_squarefree (squarefree h)
  have hit := possible_of_solution true (some (10^26)) 200 (by decide : 1 < 5)
    (le_refl n.primeFactors.card)
    (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, factors_ge_five h hd q hq⟩)
    hk le_rfl (fun _ => rfl) (a := 1) (by simp [hs]; exact hn)
    (by rw [one_mul, hs, ← totient_product (squarefree h)]; exact he)
  rw [size_check _ (mem_Icc.mpr ⟨fifteen_le_card h, hr⟩)] at hit
  contradiction

theorem prime_of_le_ten_pow_26 {n : ℕ} (hn : 1 < n) (hd : n.totient ∣ n-1)
    (hu : n ≤ 10^26) : n.Prime := by
  by_contra hc
  exact (ten_pow_26_lt (n := n) ⟨hn, hd, hc⟩).not_ge hu

-- Retain the original statements for downstream users.
theorem fourteen_le_card {n : ℕ} (h : Counterexample n) : 14 ≤ n.primeFactors.card :=
  le_trans (by decide : 14 ≤ 15) (fifteen_le_card h)

theorem prime_of_card_le_thirteen {n : ℕ} (hn : 1 < n) (hd : n.totient ∣ n-1)
    (hr : n.primeFactors.card ≤ 13) : n.Prime :=
  prime_of_card_le_fourteen hn hd (hr.trans (by decide))

theorem size_gt {n : ℕ} (h : Counterexample n) : 10^23 < n :=
  lt_trans (by decide : (10:ℕ)^23 < 10^26) (ten_pow_26_lt h)

theorem prime_of_le_ten_pow_23 {n : ℕ} (hn : 1 < n) (hd : n.totient ∣ n-1)
    (hu : n ≤ 10^23) : n.Prime :=
  prime_of_le_ten_pow_26 hn hd (hu.trans (by decide))

end ConjectureLab.LehmerTotient

namespace LehmerStepAudit
open ConjectureLab.LehmerTotient

/-- Left to Solve, oeis-a339907.R1.H1, reduction PR 256338. -/
theorem a339907_R1_H1 :
    ∀ n k : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card → n.primeFactors.card ≤ 14 →
    2 ≤ k → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → k * Nat.totient n ≠ n - 1 := by
  intro n k _ _ h3 h14 _ _ eq
  have hn := Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (show 0 < n.primeFactors.card by omega))
  have hd : n.totient ∣ n - 1 := ⟨k, eq.symm.trans (Nat.mul_comm _ _)⟩
  have hp := prime_of_card_le_fourteen hn hd h14
  simp [hp.primeFactors] at h3

/-- Left to Solve, oeis-a215486.R1.H2.R1.H2.R1.H1. -/
theorem a215486_R1_H2_R1_H2_R1_H1 :
    ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime → Squarefree n →
    4 ≤ n.primeFactors.card → n.primeFactors.card ≤ 13 →
    (n - 1) % Nat.totient n ≠ 0 := by
  intro n hn _ hc _ _ h13 hz
  exact hc (prime_of_card_le_thirteen (by omega) (Nat.dvd_of_mod_eq_zero hz) h13)

#print axioms a339907_R1_H1
#print axioms a215486_R1_H2_R1_H2_R1_H1
end LehmerStepAudit
