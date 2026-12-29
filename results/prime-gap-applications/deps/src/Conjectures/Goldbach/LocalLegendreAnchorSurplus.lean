module

public import Conjectures.Goldbach.LocalLegendreRowAnchors

@[expose] public section
namespace LocalGoldbach.RowLCM
open Finset

private theorem positive_quot {x c : ℕ} (hx : x≠0) : x / c.gcd x≠0 := by
  have := Nat.div_mul_cancel (Nat.gcd_dvd_right c x)
  intro z; rw [z,zero_mul] at this; exact hx this.symm

theorem valuation_envelope {D : Finset ℕ} {b : ℕ → ℕ} {C : ℕ} (hc : C≠0)
    (hb : ∀ d∈D, b d≠0) (q : ℕ) :
    (envelope D b C).factorization q=C.factorization q+
      ∑ d∈D, ((b d).factorization q-C.factorization q) := by
  have nz (d) (hd : d∈D) := positive_quot (c:=C) (hb d hd)
  unfold envelope
  rw [Nat.factorization_mul hc (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
    Nat.factorization_prod_apply nz]
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [Nat.factorization_div (Nat.gcd_dvd_right C (b d)),Nat.factorization_gcd hc (hb d hd)]
  simp only [Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

def hits (D : Finset ℕ) (j : ℕ) := D.filter fun d => d∣j

private theorem row_bounds {n m : ℕ} (h : m∈row n) : n^2 < m ∧ m < (n+1)^2 :=
  mem_Ioo.mp (mem_filter.mp h).1

private theorem block_nz {n d : ℕ} : mass (block (row n) d)≠0 := by
  apply prod_ne_zero_iff.mpr
  intro m hm
  have := (row_bounds (mem_filter.mp hm).1).1; omega

private theorem multiple_nz {n d : ℕ} (h : d∈labels n) : multiples n d≠0 := by
  obtain ⟨b,p⟩ := mem_filter.mp h
  have := (mem_Icc.mp b).1
  rw [multiples_eq (by omega) (p.odd_of_ne_two (by omega))]
  exact block_nz

private theorem block_valuation {n q j : ℕ} (hq : q.Prime) (hn : n < q)
    (hm : q*j∈row n) {d : ℕ} (hd : d∈labels n) :
    (multiples n d).factorization q = if d∣j then 1 else 0 := by
  have ub := (row_bounds hm).2
  have qpos := hq.pos
  have jq : j < q := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left (show n+1 ≤ q by omega) 2
    have h2 := Nat.mul_le_mul_left q h
    exact (not_lt_of_ge (h1.trans (by simpa only [pow_two] using h2))) ub
  have jp : j≠0 := by rintro rfl; have := (row_bounds hm).1; simp at this
  have hj : ¬q∣j := fun h => (not_le_of_gt jq) (Nat.le_of_dvd (by omega) h)
  have val : (q*j).factorization q=1 := by
    simp [Nat.factorization_mul hq.ne_zero jp,Nat.factorization_eq_zero_of_not_dvd hj,hq.factorization_self]
  obtain ⟨bounds,dp⟩ := mem_filter.mp hd
  obtain ⟨d3,dn⟩ := mem_Icc.mp bounds
  have ndq : ¬d∣q := fun h => (by omega : d≠q) ((Nat.prime_dvd_prime_iff_eq dp hq).mp h)
  rw [multiples_eq (by omega) (dp.odd_of_ne_two (by omega))]
  unfold mass
  rw [Nat.factorization_prod_apply (fun x hx => by have := (row_bounds (mem_filter.mp hx).1).1; omega)]
  have unique {x : ℕ} (hx : x∈block (row n) d) (div : q∣x) : x=q*j :=
    unique_multiple hn (mem_filter.mp hx).1 hm div (dvd_mul_right _ _)
  by_cases h : d∣j
  · have hmem : q*j∈block (row n) d := mem_filter.mpr ⟨hm,dvd_mul_of_dvd_right h q⟩
    rw [sum_eq_single_of_mem (q*j) hmem (fun x hx ne => Nat.factorization_eq_zero_of_not_dvd
      (fun hv => ne (unique hx hv))),val,ite_eq_left h]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro x hx; apply Nat.factorization_eq_zero_of_not_dvd
    intro hv; obtain rfl := unique hx hv
    exact h ((dp.dvd_mul.mp (mem_filter.mp hx).2).resolve_left ndq)

private theorem lcm_binary {D : Finset ℕ} {b : ℕ → ℕ} {q j : ℕ}
    (nz : ∀ d∈D, b d≠0) (vals : ∀ d∈D, (b d).factorization q=if d∣j then 1 else 0) :
    (D.lcm b).factorization q=if (hits D j).Nonempty then 1 else 0 := by
  classical
  rw [Finset.factorization_lcm nz]
  by_cases hit : (hits D j).Nonempty
  · obtain ⟨d,hd⟩ := hit
    obtain ⟨hd',div⟩ := mem_filter.mp hd
    rw [ite_eq_left ⟨d,hd⟩]
    apply le_antisymm
    · apply Finset.sup_le_iff.mpr; intro i hi; rw [vals i hi]; split <;> omega
    · have := le_sup (s:=D) (f:=fun d => (b d).factorization q) hd'
      rwa [vals d hd',ite_eq_left div] at this
  · rw [ite_eq_right hit]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le_iff.mpr; intro i hi
    have hn : ¬i∣j := fun dv => hit ⟨i,mem_filter.mpr ⟨hi,dv⟩⟩
    simp [vals i hi,hn]

/-- For a large prime with an odd multiple in the row, the excess over the
composite product is entirely determined by that multiple's small cofactor. -/
theorem surplus_at_multiple {n q j : ℕ} (hq : q.Prime) (hn : n < q) (hm : q*j∈row n)
    {D : Finset ℕ} (sub : D⊆labels n) :
    ((estimate n D)/(content n (row n))).factorization q =
      if (hits D j).Nonempty then 0 else (hits (labels n) j).card-1 := by
  classical
  let b := multiples n
  have nz : ∀ d∈labels n, b d≠0 := fun _ h => multiple_nz h
  have nzD : ∀ d∈D, b d≠0 := fun _ h => nz _ (sub h)
  have val := fun d (hd : d∈labels n) => block_valuation hq hn hm hd
  have anc := lcm_binary (q:=q) nzD (fun d hd => val d (sub hd))
  have full := lcm_binary nz val
  have heq : content n (row n)=(labels n).lcm b := by
    apply Finset.lcm_congr rfl
    intro d hd
    obtain ⟨h,p⟩ := mem_filter.mp hd; have := (mem_Icc.mp h).1
    exact (multiples_eq (by omega) (p.odd_of_ne_two (by omega))).symm
  rw [Nat.factorization_div (content_dvd_estimate n D),Finsupp.tsub_apply,heq,full]
  change (envelope (labels n) b (D.lcm b)).factorization q - _ = _
  rw [valuation_envelope (by simpa using nzD) nz,anc]
  by_cases yes : (hits D j).Nonempty
  · obtain ⟨i,hi⟩ := yes
    have other : (hits (labels n) j).Nonempty := ⟨i,mem_filter.mpr ⟨sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩⟩
    have yes : (hits D j).Nonempty := ⟨i,hi⟩
    simp only [ite_eq_left yes,ite_eq_left other]
    have zero : (∑ d∈labels n, ((b d).factorization q-1))=0 := by
      apply sum_eq_zero; intro d hd; rw [val d hd]; split <;> decide
    rw [zero]
  · simp only [ite_eq_right yes,Nat.sub_zero,zero_add]
    rw [sum_congr rfl val]
    simp only [sum_boole]
    change (hits (labels n) j).card-_ = _
    split_ifs with h
    · rfl
    · rw [not_nonempty_iff_eq_empty.mp h]; rfl


private theorem some_multiple {n q : ℕ} (hq : q.Prime) {D : Finset ℕ} (sub : D⊆labels n)
    (div : q∣estimate n D) : ∃ m∈row n, q∣m := by
  let b := multiples n
  suffices h : ∃ d∈labels n, q∣b d by
    obtain ⟨d,hd,dv⟩ := h
    obtain ⟨bd,p⟩ := mem_filter.mp hd
    have := (mem_Icc.mp bd).1
    change q∣multiples n d at dv
    rw [multiples_eq (by omega) (p.odd_of_ne_two (by omega))] at dv
    obtain ⟨m,hm,hq⟩ := (hq.prime.dvd_finsetProd_iff id).mp dv
    exact ⟨m,(mem_filter.mp hm).1,hq⟩
  change q ∣ (D.lcm b) * _ at div
  rcases hq.dvd_mul.mp div with left|right
  · obtain ⟨d,hd,dv⟩ := (hq.prime.dvd_finsetProd_iff b).mp (left.trans (D.lcm_dvd_prod b))
    exact ⟨d,sub hd,dv⟩
  · obtain ⟨d,hd,dv⟩ := (hq.prime.dvd_finsetProd_iff _).mp right
    exact ⟨d,hd,dv.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))⟩

def excess (n : ℕ) (D : Finset ℕ) := estimate n D / content n (row n)

private theorem estimate_nz {n : ℕ} {D : Finset ℕ} (sub : D⊆labels n) : estimate n D≠0 := by
  have hz : D.lcm (multiples n)≠0 := by simpa using fun d (hd : d∈D) => multiple_nz (sub hd)
  exact mul_ne_zero hz (prod_ne_zero_iff.mpr fun d hd => positive_quot (multiple_nz hd))

theorem excess_nz {n : ℕ} {D : Finset ℕ} (sub : D⊆labels n) : excess n D≠0 := by
  have h := Nat.div_mul_cancel (content_dvd_estimate n D)
  change excess n D * _ = _ at h
  intro he; rw [he,zero_mul] at h; exact estimate_nz sub h.symm

/-- Above n every excess prime comes from a cofactor with two distinct
unmerged prime labels. Including all labels up to z bounds its size. -/
theorem excess_pair {n z q : ℕ} {D : Finset ℕ} (sub : D⊆labels n)
    (inc : ∀ d∈labels n, d ≤ z → d∈D) (hp : q.Prime) (hq : n < q)
    (dv : q∣excess n D) :
    ∃ j ≤ n, q*j∈row n ∧ ∃ a∈labels n, ∃ b∈labels n,
      z < a ∧ z < b ∧ a ≠ b ∧ a*b ≤ j := by
  have he : q∣estimate n D := dv.trans (Nat.div_dvd_of_dvd (content_dvd_estimate n D))
  obtain ⟨_,hm,j,rfl⟩ := some_multiple hp sub he
  have vpos : (excess n D).factorization q≠0 := by
    intro eq
    rcases (Nat.factorization_eq_zero_iff _ _).mp eq with h|h|h
    · exact h hp
    · exact h dv
    · exact excess_nz sub h
  have val := surplus_at_multiple hp hq hm sub
  change (excess n D).factorization q=_ at val
  split_ifs at val with hit
  · exact (vpos val).elim
  have many : 1 < (hits (labels n) j).card := by omega
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp many
  obtain ⟨al,ad⟩ := mem_filter.mp ha
  obtain ⟨bl,bd⟩ := mem_filter.mp hb
  have large (i : ℕ) (il : i∈labels n) (di : i∣j) : z < i := by
    by_contra! h
    exact hit ⟨i,mem_filter.mpr ⟨inc i il h,di⟩⟩
  have za := large a al ad
  have zb := large b bl bd
  have ab := ((Nat.coprime_primes (mem_filter.mp al).2 (mem_filter.mp bl).2).mpr ne).mul_dvd_of_dvd_of_dvd ad bd
  obtain ⟨lo,hi⟩ := row_bounds hm
  have jp : 0 < j := by by_contra! h; simp [show j=0 by omega] at lo
  have jn : j ≤ n := by
    by_contra! hg
    have := Nat.mul_le_mul (show n+1 ≤ q by omega) (show n+1 ≤ j by omega)
    rw [pow_two] at hi; omega
  exact ⟨j,jn,hm,a,al,b,bl,za,zb,ne,Nat.le_of_dvd jp ab⟩

theorem excess_location {n z q : ℕ} {D : Finset ℕ} (sub : D⊆labels n)
    (inc : ∀ d∈labels n, d ≤ z → d∈D) (hp : q.Prime) (hq : n < q)
    (dv : q∣excess n D) :
    ∃ j ≤ n, q*j∈row n ∧ (z+1)*(z+2) ≤ j := by
  obtain ⟨j,jn,hm,a,_,b,_,za,zb,ne,size⟩ := excess_pair sub inc hp hq dv
  refine ⟨j,jn,hm,le_trans ?_ size⟩
  by_cases order : a < b
  · exact Nat.mul_le_mul (by omega) (by omega)
  · rw [mul_comm a b]; exact Nat.mul_le_mul (by omega) (by omega)

theorem square_root_cutoff {n z : ℕ} {D : Finset ℕ} (sub : D⊆labels n)
    (inc : ∀ d∈labels n, d ≤ z → d∈D) (hn : n < (z+1)*(z+2)) :
    ∀ q∈(excess n D).primeFactors, q ≤ n := by
  intro q h
  obtain ⟨hp,dv,_⟩ := Nat.mem_primeFactors.mp h
  by_contra! big
  obtain ⟨_,j,_,sz⟩ := excess_location sub inc hp big dv
  omega

#print axioms surplus_at_multiple
#print axioms square_root_cutoff
end LocalGoldbach.RowLCM
