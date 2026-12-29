module

public import Conjectures.Goldbach.LocalLegendreAnchorSurplus

@[expose] public section
namespace LocalGoldbach.RowLCM
open Finset

/-- Finite correction computed solely from valuations at primes up to t. -/
def correction (n t : ℕ) (D : Finset ℕ) :=
  ∏ p ∈ (Icc 2 t).filter Nat.Prime,
    p^((estimate n D).factorization p-(mass (row n)).factorization p)

private theorem small_val {n p : ℕ} {D : Finset ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (hsmall : p ≤ n^2) :
    (estimate n D).factorization p-(mass (row n)).factorization p=(excess n D).factorization p := by
  have he := Nat.factorization_div (content_dvd_estimate n D)
  change (excess n D).factorization=_ at he
  rw [he,Finsupp.tsub_apply,factor_row hn (S:=row n) (fun _ h => h)]
  let P := (row n).filter Nat.Prime
  have nz : mass P≠0 := by
    apply prod_ne_zero_iff.mpr; exact fun m h => (mem_filter.mp h).2.ne_zero
  have nzC : content n (row n)≠0 := by
    rw [content_eq hn (fun _ h => h)]
    apply prod_ne_zero_iff.mpr
    intro m hm
    have := (mem_Ioo.mp (mem_filter.mp (mem_filter.mp hm).1).1).1; omega
  have nd : ¬p∣mass P := by
    intro div
    obtain ⟨m,hm,dv⟩ := (hp.prime.dvd_finsetProd_iff id).mp div
    obtain ⟨hr,mp⟩ := mem_filter.mp hm
    have eq := (Nat.prime_dvd_prime_iff_eq hp mp).mp dv
    have := (mem_Ioo.mp (mem_filter.mp hr).1).1; omega
  change _ - (mass P * _).factorization p = _
  rw [Nat.factorization_mul nz nzC,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,zero_add]

/-- Factor the excess into the measured low-prime part and its remaining prime powers. -/
theorem split_correction {n t : ℕ} (hn : 2 ≤ n) {D : Finset ℕ} (sub : D⊆labels n)
    (ht : t ≤ n^2) :
    excess n D = correction n t D *
      ∏ p∈(excess n D).primeFactors.filter (fun p => t < p), p^(excess n D).factorization p := by
  let E := excess n D
  let Q := (Icc 2 t).filter Nat.Prime
  let L := E.primeFactors.filter (fun p => p ≤ t)
  have subQ : L⊆Q := by
    intro p hp
    obtain ⟨h,b⟩ := mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.two_le,b⟩,prime⟩
  have eq : correction n t D=∏ p∈L, p^E.factorization p := by
    calc
      _ = ∏ p∈Q, p^E.factorization p := by
        apply prod_congr rfl
        intro p hp
        obtain ⟨bound,prime⟩ := mem_filter.mp hp
        rw [small_val hn prime ((mem_Icc.mp bound).2.trans ht)]
      _ = _ := by
        symm
        apply prod_subset subQ
        intro p hp out
        have nop : p∉E.primeFactors := fun h => out (mem_filter.mpr ⟨h,(mem_Icc.mp (mem_filter.mp hp).1).2⟩)
        have h := Finsupp.notMem_support_iff.mp (show p∉E.factorization.support from nop)
        simp [h]
  rw [eq]
  exact (Nat.prod_primeFactors_pow_factorization (excess_nz sub)).trans
    (by simpa only [not_le] using
      (prod_filter_mul_prod_filter_not E.primeFactors (fun p => p ≤ t) (fun p => p^E.factorization p)).symm)

theorem recover_of_support {n t : ℕ} (hn : 2 ≤ n) {D : Finset ℕ} (sub : D ⊆ labels n)
    (hi : t ≤ n^2) (support : ∀ q∈(excess n D).primeFactors, q ≤ t) :
    mass (row n)*correction n t D = estimate n D * mass ((row n).filter Nat.Prime) := by
  have empty : (excess n D).primeFactors.filter (fun q => t < q)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q h
    exact (not_lt_of_ge (support q (mem_filter.mp h).1)) (mem_filter.mp h).2
  have e := split_correction hn sub hi
  rw [empty,prod_empty,mul_one] at e
  have split := Nat.div_mul_cancel (content_dvd_estimate n D)
  change excess n D * content n (row n) = _ at split
  rw [←e,factor_row hn (fun _ h => h),←split]; ring

theorem recovery_iff_support {n t : ℕ} (hn : 2 ≤ n) {D : Finset ℕ} (sub : D ⊆ labels n)
    (hi : t ≤ n^2) :
    mass (row n)*correction n t D = estimate n D * mass ((row n).filter Nat.Prime) ↔
      ∀ q∈(excess n D).primeFactors, q ≤ t := by
  refine ⟨?_,recover_of_support hn sub hi⟩
  intro eq q hq
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hq
  have split := Nat.div_mul_cancel (content_dvd_estimate n D)
  change excess n D * content n (row n) = estimate n D at split
  have lower : 0 < mass (row n) := prod_pos fun m hm =>
    (Nat.zero_le _).trans_lt (mem_Ioo.mp (mem_filter.mp hm).1).1
  have same : mass (row n)*correction n t D = mass (row n)*excess n D := by
    rw [eq, ←split,factor_row hn (fun _ h => h)]; ring
  rw [←Nat.eq_of_mul_eq_mul_left lower same] at dv
  obtain ⟨p,hp,div⟩ := (prime.prime.dvd_finsetProd_iff _).mp dv
  have qp := prime.dvd_of_dvd_pow div
  rw [(Nat.prime_dvd_prime_iff_eq prime (mem_filter.mp hp).2).mp qp]
  exact (mem_Icc.mp (mem_filter.mp hp).1).2

/-- A smaller anchor cutoff can be traded against a larger correction cutoff.
Neither input uses primality tests in the target interval. -/
theorem corrected_at_cutoffs {n z t : ℕ} (hn : 2 ≤ n) {D : Finset ℕ} (sub : D⊆labels n)
    (inc : ∀ d∈labels n, d ≤ z → d∈D) (lo : n ≤ t) (hi : t ≤ n^2)
    (cut : n < (z+1)*(z+2) ∨ (n+1)^2 ≤ (t+1)*((z+1)*(z+2))) :
    mass (row n)*correction n t D = estimate n D * mass ((row n).filter Nat.Prime) := by
  apply recover_of_support hn sub hi
  intro q hd
  by_contra! qt
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hd
  obtain ⟨j,jn,hm,b⟩ := excess_location sub inc prime (by omega) dv
  have upper := (mem_Ioo.mp (mem_filter.mp hm).1).2
  have lower : (t+1)*((z+1)*(z+2)) ≤ q*j := Nat.mul_le_mul qt b
  rcases cut with h|h <;> omega

theorem corrected_identity {n z : ℕ} (hn : 2 ≤ n) {D : Finset ℕ} (sub : D⊆labels n)
    (inc : ∀ d∈labels n, d ≤ z → d∈D) (cut : n < (z+1)*(z+2)) :
    mass (row n)*correction n n D = estimate n D * mass ((row n).filter Nat.Prime) :=
  corrected_at_cutoffs hn sub inc le_rfl (Nat.le_self_pow (by decide) n) (Or.inl cut)

/-- A single gcd removes all overcount, for any subset of anchor labels. -/
theorem gcd_content {n : ℕ} (hn : 2 ≤ n) {D : Finset ℕ} (sub : D ⊆ labels n) :
    Nat.gcd (mass (row n)) (estimate n D) = content n (row n) := by
  have cop : Nat.Coprime (mass ((row n).filter Nat.Prime)) (excess n D) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨hr,prime⟩ := mem_filter.mp hp
    apply prime.coprime_iff_not_dvd.mpr
    intro dv
    have sq := (mem_Ioo.mp (mem_filter.mp hr).1).1
    have large : n < p := (Nat.le_self_pow (by decide : 2≠0) n).trans_lt sq
    have noLabel : ∀ d∈labels n, d ≤ 0 → d∈D := by
      intro d hd; have := (mem_Icc.mp (mem_filter.mp hd).1).1; omega
    obtain ⟨j,_,hj,bound⟩ := excess_location sub noLabel prime large dv
    have eq := unique_multiple large hj hr (dvd_mul_right p j) (dvd_refl p)
    change 2 ≤ j at bound
    have twice := Nat.mul_le_mul_left p bound
    have := prime.pos
    omega
  have e := Nat.div_mul_cancel (content_dvd_estimate n D)
  change excess n D * content n (row n) = estimate n D at e
  rw [factor_row hn (fun _ h => h),←e,Nat.gcd_mul_right,cop.gcd_eq_one,one_mul]

/-- A single modular nonzero test is equivalent to existence in this row. -/
theorem residue_iff {n : ℕ} (hn : 2 ≤ n) {D : Finset ℕ} (sub : D ⊆ labels n) :
    estimate n D % mass (row n) ≠ 0 ↔ ∃ p∈row n, Nat.Prime p := by
  change (¬ _ % _ = 0) ↔ _
  rw [←Nat.dvd_iff_mod_eq_zero,←Nat.gcd_eq_left_iff_dvd,gcd_content hn sub,
      factor_row hn (fun _ h => h)]
  let P := (row n).filter Nat.Prime
  let L := content n (row n)
  have lp : 0 < L := by
    dsimp [L]; rw [content_eq hn (fun _ h=>h)]
    exact prod_pos fun m hm => (mem_Ioo.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
      |> lt_of_le_of_lt (Nat.zero_le _)
  change L ≠ mass P * L ↔ _
  constructor
  · intro ne
    by_contra! h
    have empty : P=∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
      h p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
    simp [empty,mass] at ne
  · rintro ⟨p,hr,prime⟩ eq
    have div : p ∣ mass P := dvd_prod_of_mem id (mem_filter.mpr ⟨hr,prime⟩)
    have unit : 1 = mass P := Nat.eq_of_mul_eq_mul_right lp (by simpa only [one_mul] using eq)
    exact prime.not_dvd_one (unit ▸ div)

#print axioms gcd_content
#print axioms residue_iff

private theorem distinct_primes_above (z r : ℕ) : ∃ S : Finset ℕ, S.card=r ∧
    ∀ d∈S, d.Prime ∧ 2 < d ∧ z < d := by
  induction r with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ r ih =>
    obtain ⟨S,sz,hs⟩ := ih
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (S.sup id+z+3)
    have np : p∉S := by
      intro h
      have hle : p ≤ S.sup id := Finset.le_sup (f:=id) h
      omega
    exact ⟨insert p S,by simp [np,sz],by
      intro d hd
      rcases mem_insert.mp hd with rfl|h
      · exact ⟨prime,by omega,by omega⟩
      · exact hs d h⟩

/-- Fixed anchor cutoffs allow arbitrarily high powers of a single prime
larger than the row index in the overestimate, arbitrarily far out. -/
theorem unbounded_surplus (z r T : ℕ) : ∃ n > T, ∃ q > n, q.Prime ∧
    q^r ∣ excess n ((labels n).filter (fun d => d ≤ z)) := by
  obtain ⟨S,sz,spec⟩ := distinct_primes_above z (r+1)
  let j := S.prod id
  have jpos : 0 < j := prod_pos (fun p h => (spec p h).1.pos)
  obtain ⟨q,scale,hq⟩ := Nat.exists_infinite_primes ((T+j+3)^2+1)
  have tj : T+j+3 < q := by have := Nat.le_self_pow (by decide : 2≠0) (T+j+3); omega
  let n := (q*j).sqrt
  have low : T+j+3 ≤ n := Nat.le_sqrt'.mpr (by have := Nat.le_mul_of_pos_right q jpos; omega)
  have high : n < q := Nat.sqrt_lt'.mpr (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) hq.pos)
  have pin : n^2 < q*j := by
    apply lt_of_le_of_ne (Nat.sqrt_le' _)
    intro sq
    have hv := hq.dvd_of_dvd_pow (show q∣n^2 by rw [sq]; exact dvd_mul_right _ _)
    exact (not_le_of_gt high) (Nat.le_of_dvd (by omega) hv)
  have oddj : Odd j := by
    apply Nat.odd_iff.mpr
    by_contra! h
    have div : 2∣j := by omega
    obtain ⟨p,hp,dv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp div
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (spec p hp).1).mp dv
    have := (spec p hp).2.1; omega
  have hm : q*j∈row n := mem_filter.mpr ⟨mem_Ioo.mpr ⟨pin,Nat.lt_succ_sqrt' _⟩,
    Nat.odd_iff.mp ((hq.odd_of_ne_two (by omega)).mul oddj)⟩
  let D := (labels n).filter (fun d => d ≤ z)
  have sub : D⊆labels n := filter_subset ..
  have empty : ¬(hits D j).Nonempty := by
    rintro ⟨d,hd⟩
    obtain ⟨hD,dv⟩ := mem_filter.mp hd
    obtain ⟨dl,le⟩ := mem_filter.mp hD
    have dp := (mem_filter.mp dl).2
    obtain ⟨p,hp,factor⟩ := (dp.prime.dvd_finsetProd_iff id).mp dv
    have eq := (Nat.prime_dvd_prime_iff_eq dp (spec p hp).1).mp factor
    have := (spec p hp).2.2; omega
  have incl : S⊆hits (labels n) j := by
    intro p hp
    have h := spec p hp
    have dv : p∣j := dvd_prod_of_mem id hp
    have bd := Nat.le_of_dvd jpos dv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h.1⟩,dv⟩
  have val := surplus_at_multiple hq high hm sub
  rw [ite_eq_right empty] at val
  have card := card_le_card incl
  change (excess n D).factorization q=_ at val
  refine ⟨n,by omega,q,high,hq,?_⟩
  exact (hq.pow_dvd_iff_le_factorization (excess_nz sub)).mpr (by omega)

#print axioms corrected_at_cutoffs
#print axioms corrected_identity
#print axioms unbounded_surplus
end LocalGoldbach.RowLCM
