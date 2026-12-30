module

public import ConjectureLab.LehmerTotient.TailSieve
import Mathlib.Tactic.Ring

/-! Combinatorial steps in the counting argument. All inequalities
in the recovery lemma are expressed over natural numbers. -/

@[expose] public section

namespace ConjectureLab.LehmerTotient
open Finset

/-- If a proper prefix has product A, its next prime is below (A+1) times
the number of remaining primes. -/
theorem prefix_growth {s : Finset ℕ} {A B q : ℕ} (hb : 2 ≤ B)
    (hm : q ∈ s) (hq : 1 < q) (hs : ∀ p ∈ s, q ≤ p)
    (eq : A * (∏ p ∈ s, p) = B * (∏ p ∈ s, (p-1)) + 1) :
    q < s.card*(A+1) := by
  have hba : A < B := by
    by_contra! h
    have hlt : (∏ p ∈ s, (p-1)) < ∏ p ∈ s, p := prod_lt_prod_of_nonempty₀
      (fun p hp => by have := hs p hp; omega)
      (fun p hp => by have := hs p hp; omega) ⟨q, hm⟩
    have hi := Nat.mul_le_mul h (show (∏ p ∈ s, (p-1)) + 1 ≤ ∏ p ∈ s, p from hlt)
    rw [Nat.mul_add, mul_one] at hi
    omega
  have hx : B ≤ (A+1)*(B-A) := by
    have h := Nat.le_mul_of_pos_right A (show 0 < B-A by omega)
    rw [Nat.add_mul, one_mul]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := B-A)
  exact (tail_count_bound hba hq hs eq).trans_le
    ((Nat.mul_le_mul_left _ hx).trans (le_of_eq (by ring)))

private def DenseDivisors (c n : ℕ) : Prop :=
  ∀ y : ℕ, 0 < y → y ≤ n → ∃ d, d ∣ n ∧ d ≤ y ∧ y < c*d

private theorem dense_step {c n p : ℕ} (h : DenseDivisors c n)
    (hp : 0 < p) (hs : p ≤ c*n) : DenseDivisors c (p*n) := by
  intro y hy hn
  by_cases small : y ≤ n
  · obtain ⟨d,hd,hdy,hc⟩ := h y hy small
    exact ⟨d,dvd_mul_of_dvd_right hd p,hdy,hc⟩
  by_cases mid : y < p
  · exact ⟨n,dvd_mul_left _ _,by omega,by omega⟩
  have hdiv : y / p ≤ n := by
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_div_le y p).trans hn) hp
  obtain ⟨d,hd,hdy,hc⟩ := h _ (Nat.div_pos (by omega : p ≤ y) hp) hdiv
  refine ⟨p*d,Nat.mul_dvd_mul_left p hd,
    (Nat.mul_le_mul_left _ hdy).trans (Nat.mul_div_le y p), ?_⟩
  exact ((Nat.div_lt_iff_lt_mul hp).mp hc).trans_eq (by ring)

/-- A dense divisor interval, in a form that is valid down to y=1. -/
theorem divisor_interval {n : ℕ} (h : Counterexample n)
    (y : ℕ) (hy : 0 < y) (hn : y ≤ n) :
    ∃ d, d ∣ n ∧ d ≤ y ∧ y < (2*n.primeFactors.card+2)*d := by
  obtain ⟨k,hk,eq⟩ := exists_index h
  let P := n.primeFactors
  let c := 2*P.card+2
  have aux : ∀ s : Finset ℕ, s ⊆ P →
      (∀ p ∈ s, ∀ q ∈ P, q < p → q ∈ s) → DenseDivisors c (∏ p ∈ s, p) := by
    intro s
    induction s using Finset.induction_on_max with
    | empty =>
      intro _ _ t ht hle
      rw [prod_empty] at *
      exact ⟨1,dvd_refl _,ht,by unfold c; omega⟩
    | insert p s hmax ih =>
      intro hsub hinit
      have hp := hsub (mem_insert_self p s)
      have hss : s ⊆ P := fun q hq => hsub (mem_insert_of_mem hq)
      have hns : p ∉ s := fun hh => (lt_irrefl p) (hmax p hh)
      have dens := ih hss (by
        intro a ha q hq hqa
        exact (mem_insert.mp (hinit a (mem_insert_of_mem ha) q hq hqa)).resolve_left
          (hqa.trans (hmax a ha)).ne)
      let t := P \ s
      have hpm : p ∈ t := mem_sdiff.mpr ⟨hp,hns⟩
      have hmin : ∀ q ∈ t, p ≤ q := by
        intro q hq
        obtain ⟨hm,he⟩ := mem_sdiff.mp hq
        by_contra! hl
        exact he ((mem_insert.mp (hinit p (mem_insert_self p s) q hm hl)).resolve_left hl.ne)
      have hsplit := split_factors h eq (show t ⊆ P from sdiff_subset)
      have hh : P \ t = s := by
        ext q
        simp only [t,mem_sdiff]
        exact ⟨fun hh => by tauto, fun hh => ⟨hss hh,fun hh' => hh'.2 hh⟩⟩
      change (∏ q ∈ P \ t, q) * (∏ q ∈ t, q) =
        (k * ∏ q ∈ P \ t, (q-1)) * (∏ q ∈ t, (q-1)) + 1 at hsplit
      rw [hh] at hsplit
      have hpos : 0 < ∏ q ∈ s, q := prod_pos fun q hq =>
        (Nat.prime_of_mem_primeFactors (hss hq)).pos
      have hphi : 0 < ∏ q ∈ s, (q-1) := prod_pos fun q hq =>
        Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors (hss hq)).one_lt
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hbound := prefix_growth (hk.trans (Nat.le_mul_of_pos_right _ hphi))
        hpm hp'.one_lt hmin hsplit
      rw [prod_insert hns]
      apply dense_step dens hp'.pos
      have hcard : t.card ≤ P.card := card_le_card sdiff_subset
      exact hbound.le.trans ((Nat.mul_le_mul hcard
        (show (∏ q ∈ s, q)+1 ≤ 2*(∏ q ∈ s, q) by omega)).trans
        (by unfold c; rw [Nat.add_mul]; rw [← mul_assoc, mul_comm P.card 2]; omega))
  have hd := aux P (Subset.refl _) (fun _ _ _ hq _ => hq)
  unfold P at hd
  rw [Nat.prod_primeFactors_of_squarefree (squarefree h)] at hd
  exact hd y hy hn

/-- Every divisor of a counterexample is coprime to its own totient. -/
theorem reduced_ratio {n w : ℕ} (h : Counterexample n) (hw : w ∣ n) :
    w.Coprime w.totient := by
  obtain ⟨k,_,eq⟩ := exists_index h
  have hc : (k*n.totient+1).Coprime (k*n.totient) :=
    Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact hc.of_dvd (hw.trans (dvd_of_eq eq))
    ((Nat.totient_dvd_of_dvd hw).trans (dvd_mul_left _ _))

/-- The ratio is sufficiently close to the target to fix an omitted divisor.
Q is a lower bound on all remaining primes, K bounds their count.
The parameter b is k times the totient of the known part C. -/
def NearRatio (C b K Q w : ℕ) : Prop :=
  C*w ≤ b*w.totient ∧ Q*(b*w.totient-C*w) < K*(b*w.totient)

/-- The union bound converts the exact equation with an arbitrary nonempty
rough cofactor into the small interval used by recovery. -/
theorem near_of_rough_tail {C b K Q w : ℕ} {s : Finset ℕ}
    (hne : s.Nonempty) (hK : s.card ≤ K) (hQ : 1 < Q)
    (hs : ∀ p ∈ s, Q ≤ p) (hb : 2 ≤ b*w.totient)
    (eq : C*w*(∏ p ∈ s, p) = b*w.totient*(∏ p ∈ s, (p-1))+1) :
    NearRatio C b K Q w := by
  have hw : C*w < b*w.totient := by
    by_contra! h
    have hlt : (∏ p ∈ s, (p-1)) < ∏ p ∈ s, p := prod_lt_prod_of_nonempty₀
      (fun p hp => by have := hs p hp; omega)
      (fun p hp => by have := hs p hp; omega) hne
    have hi := Nat.mul_le_mul h (show (∏ p ∈ s, (p-1)) + 1 ≤ ∏ p ∈ s, p from hlt)
    rw [Nat.mul_add, mul_one] at hi
    omega
  refine ⟨hw.le, ?_⟩
  rw [mul_comm Q]
  exact (tail_count_bound hw hQ hs eq).trans_le (Nat.mul_le_mul_right _ hK)

/-- Both large-factor counting arguments amount to this uniqueness test.
Here d is fixed and M is a known divisor of the totient. -/
theorem unique_complement {d M u v : ℕ} (hd : M.Coprime d)
    (hu : d*u ≡ 1 [MOD M]) (hv : d*v ≡ 1 [MOD M]) (lu : u < M) (lv : v < M) :
    u = v := by
  have he : u % M = v % M := Nat.ModEq.cancel_left_of_coprime hd.gcd_eq_one
    (hu.trans hv.symm)
  rwa [Nat.mod_eq_of_lt lu, Nat.mod_eq_of_lt lv] at he

private theorem cross_le {C b K Q R u v : ℕ} (hu : NearRatio C b K Q u)
    (hv : NearRatio C b K Q v) (hu' : u ≤ R) (hv' : v ≤ R)
    (hvp : 0 < v) (hsep : K*b*R^2 ≤ Q*C) :
    v*u.totient ≤ u*v.totient := by
  by_contra! h
  have h₁ : C*(u*v.totient+1) ≤ b*u.totient*v.totient := calc
    _ ≤ C*(v*u.totient) := Nat.mul_le_mul_left _ h
    _ = C*v*u.totient := by ring
    _ ≤ b*v.totient*u.totient := Nat.mul_le_mul_right _ hv.1
    _ = _ := by ring
  have h₂ : C ≤ (b*u.totient-C*u)*v.totient := by
    rw [Nat.sub_mul]
    rw [Nat.mul_add, mul_one, ← mul_assoc] at h₁
    omega
  have h₃ : Q*C < K*b*R^2 := calc
    _ ≤ Q*((b*u.totient-C*u)*v.totient) := Nat.mul_le_mul_left _ h₂
    _ = Q*(b*u.totient-C*u)*v.totient := by ring
    _ < K*(b*u.totient)*v.totient :=
      Nat.mul_lt_mul_of_pos_right hu.2 (Nat.totient_pos.mpr hvp)
    _ = K*b*(u.totient*v.totient) := by ring
    _ ≤ _ := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ((Nat.totient_le u).trans hu')
        ((Nat.totient_le v).trans hv'))
  exact hsep.not_gt h₃

/-- Two reduced fractions in this interval with bounded numerator coincide. -/
theorem recover_divisor {C b K Q R u v : ℕ} (hu : NearRatio C b K Q u)
    (hv : NearRatio C b K Q v) (hu' : u ≤ R) (hv' : v ≤ R)
    (hup : 0 < u) (hvp : 0 < v) (hsep : K*b*R^2 ≤ Q*C)
    (hcu : u.Coprime u.totient) (hcv : v.Coprime v.totient) : u = v := by
  have he := le_antisymm (cross_le hu hv hu' hv' hvp hsep) (cross_le hv hu hv' hu' hup hsep)
  exact Nat.dvd_antisymm
    (hcu.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right u v.totient))
    (hcv.dvd_of_dvd_mul_right (he ▸ dvd_mul_right v u.totient))

private theorem first_crossing {D Y threshold : ℕ} (hs : D < threshold)
    (s : Finset ℕ) (hY : ∀ p ∈ s, p ≤ Y) :
    D*(∏ p ∈ s, p) < threshold ∨
      ∃ t : Finset ℕ, t ⊆ s ∧ threshold ≤ D*(∏ p ∈ t, p) ∧
        D*(∏ p ∈ t, p) ≤ threshold*Y := by
  induction s using Finset.induction_on with
  | empty => left; simpa using hs
  | @insert p s hp ih =>
    rcases ih (fun q hq => hY q (mem_insert_of_mem hq)) with h | ⟨t,ht,hl,hu⟩
    · by_cases hlt : D*(∏ q ∈ insert p s, q) < threshold
      · exact Or.inl hlt
      right
      refine ⟨insert p s, Subset.refl _, le_of_not_gt hlt, ?_⟩
      rw [prod_insert hp, mul_comm p, ← mul_assoc]
      exact Nat.mul_le_mul h.le (hY p (mem_insert_self p s))
    · exact Or.inr ⟨t,ht.trans (subset_insert p s),hl,hu⟩

/-- Transfer primes up to Y from M to D. We either reach the prescribed
interval or get a divisor containing every divisor of D*M up to Y. -/
theorem transfer_small {D M Y threshold : ℕ} (h : Squarefree M) (hD : 0 < D)
    (hd : D < threshold) :
    (∃ E, D ∣ E ∧ E ∣ D*M ∧ threshold ≤ E ∧ E ≤ threshold*Y) ∨
    (∃ E, D ∣ E ∧ E ∣ D*M ∧ E < threshold ∧
      ∀ w : ℕ, w ∣ D*M → w ≤ Y → w ∣ E) := by
  let s := M.primeFactors.filter (· ≤ Y)
  have hsub : s ⊆ M.primeFactors := filter_subset _ _
  have hdvd : ∀ t : Finset ℕ, t ⊆ s → (∏ p ∈ t, p) ∣ M := by
    intro t ht
    exact (prod_dvd_prod_of_subset t M.primeFactors (fun p : ℕ => p) (ht.trans hsub)).trans
      (Nat.prod_primeFactors_dvd M)
  rcases first_crossing hd s (Y := Y) (fun p hp => (mem_filter.mp hp).2) with
    ha | ⟨t,ht,hl,hu⟩
  · right
    refine ⟨D*(∏ p ∈ s, p),dvd_mul_right _ _,
      Nat.mul_dvd_mul_left D (hdvd s (Subset.refl _)),ha,?_⟩
    intro w hw hwy
    have hn : 0 < D*M := Nat.mul_pos hD (Nat.pos_of_ne_zero h.ne_zero)
    have hwp := Nat.pos_of_dvd_of_pos hw hn
    have hc : w.Coprime (∏ p ∈ M.primeFactors \ s, p) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp
      obtain ⟨hm,hout⟩ := mem_sdiff.mp hp
      exact ((Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hm)).mpr
        (fun dp => hout (mem_filter.mpr ⟨hm,(Nat.le_of_dvd hwp dp).trans hwy⟩))).symm
    apply hc.dvd_of_dvd_mul_right
    rw [mul_assoc, mul_comm (∏ p ∈ s, p), prod_sdiff hsub, Nat.prod_primeFactors_of_squarefree h]
    exact hw
  · exact Or.inl ⟨D*(∏ p ∈ t, p),dvd_mul_right _ _,
      Nat.mul_dvd_mul_left D (hdvd t ht),hl,hu⟩

end ConjectureLab.LehmerTotient
