module

public import Mathlib

@[expose] public section
namespace LocalGoldbach.RowLCM
open Finset

def row (n : ℕ) := (Ioo (n^2) ((n+1)^2)).filter (fun m => m%2=1)
def labels (n : ℕ) := (Icc 3 n).filter Nat.Prime
def block (S : Finset ℕ) (d : ℕ) := S.filter fun m => d∣m
def mass (S : Finset ℕ) := ∏ m ∈ S, m
def content (n : ℕ) (S : Finset ℕ) := (labels n).lcm (fun d => mass (block S d))

private theorem facts {n m : ℕ} (hm : m∈row n) : n^2 < m ∧ m < (n+1)^2 ∧ Odd m :=
  ⟨(mem_Ioo.mp (mem_filter.mp hm).1).1,(mem_Ioo.mp (mem_filter.mp hm).1).2,
   Nat.odd_iff.mpr (mem_filter.mp hm).2⟩

/-- An odd multiple of a prime larger than n occurs at most once among the odd row members. -/
theorem unique_multiple {n p a b : ℕ} (h : n < p) (ha : a∈row n) (hb : b∈row n)
    (hpa : p∣a) (hpb : p∣b) : a=b := by
  obtain ⟨la,ua,oa⟩ := facts ha
  obtain ⟨lb,ub,ob⟩ := facts hb
  obtain ⟨x,rfl⟩ := hpa
  obtain ⟨y,rfl⟩ := hpb
  have ox := Nat.odd_iff.mp (oa.of_dvd_nat (dvd_mul_left _ _))
  have oy := Nat.odd_iff.mp (ob.of_dvd_nat (dvd_mul_left _ _))
  have width : (n+1)^2=n^2+2*n+1 := by ring
  by_cases eq : x=y
  · rw [eq]
  rcases (show x+2 ≤ y ∨ y+2 ≤ x by omega) with d|d
  · have hc := Nat.mul_le_mul_left p d; rw [Nat.mul_add] at hc; omega
  · have hc := Nat.mul_le_mul_left p d; rw [Nat.mul_add] at hc; omega

private theorem small_label {n m : ℕ} (hn : 2 ≤ n) (hm : m∈row n) (hc : ¬m.Prime) :
    m.minFac ∈ labels n := by
  obtain ⟨lo,hi,od⟩ := facts hm
  have big : 1 < m := by have := Nat.le_self_pow (by decide : 2≠0) n; omega
  have p := Nat.minFac_prime (by omega : m≠1)
  have bd := Nat.minFac_sq_le_self (by omega : 0 < m) hc
  have d := od.of_dvd_nat (Nat.minFac_dvd m)
  have oddp := Nat.odd_iff.mp d
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by have := p.two_le; omega,?_⟩,p⟩
  by_contra! hh
  have := Nat.pow_le_pow_left (show n+1 ≤ m.minFac by omega) 2
  omega

private theorem mass_dvd {S T : Finset ℕ} (h : S⊆T) : mass S∣mass T :=
  prod_dvd_prod_of_subset _ _ id h

private theorem mass_ne_zero {S : Finset ℕ} {n : ℕ} (hs : S⊆row n) : mass S≠0 := by
  apply prod_ne_zero_iff.mpr
  intro m hm; have := (facts (hs hm)).1; omega

private theorem block_composite {n d : ℕ} {S : Finset ℕ} (hs : S⊆row n) (hd : d∈labels n) :
    block S d ⊆ S.filter (fun m => ¬m.Prime) := by
  intro m h
  obtain ⟨hm,hdiv⟩ := mem_filter.mp h
  obtain ⟨b,p⟩ := mem_filter.mp hd
  have dn := (mem_Icc.mp b).2
  refine mem_filter.mpr ⟨hm,fun mp => ?_⟩
  have eq := (Nat.prime_dvd_prime_iff_eq p mp).mp hdiv
  have := (facts (hs hm)).1
  have := Nat.le_self_pow (by decide : 2≠0) n
  omega

private theorem capture {n p : ℕ} {S : Finset ℕ} (hn : 2 ≤ n) (hs : S⊆row n) (hp : p.Prime)
    {m : ℕ} (hm : m∈S) (hc : ¬m.Prime) (hpm : p∣m) :
    ∃ d ∈ labels n, ∀ x ∈ S, p∣x → d∣x := by
  by_cases h : p ≤ n
  · have od := Nat.odd_iff.mp ((facts (hs hm)).2.2.of_dvd_nat hpm)
    exact ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hp.two_le; omega,h⟩,hp⟩,fun _ _ hd => hd⟩
  · refine ⟨m.minFac,small_label hn (hs hm) hc,fun x hx hd => ?_⟩
    rw [unique_multiple (by omega) (hs hx) (hs hm) hd hpm]; exact Nat.minFac_dvd m

/-- The least common multiple of block products retains the entire product
of composite members, with all multiplicities. This holds for arbitrary subwindows. -/
theorem content_eq {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hs : S⊆row n) :
    content n S = mass (S.filter fun m => ¬m.Prime) := by
  let C := S.filter (fun m => ¬m.Prime)
  have hc : C⊆row n := (filter_subset _ _).trans hs
  have forward : content n S∣mass C := lcm_dvd fun d hd => mass_dvd (block_composite hs hd)
  have nz := mass_ne_zero hc
  have nz' : content n S≠0 := by intro z; rw [z,zero_dvd_iff] at forward; exact nz forward
  apply Nat.dvd_antisymm forward
  apply (Nat.factorization_le_iff_dvd nz nz').mp
  intro p
  by_cases prime : p.Prime
  · by_cases hd : ∃ m ∈ C, p∣m
    · obtain ⟨m,hm,hpm⟩ := hd
      obtain ⟨hS,hc'⟩ := mem_filter.mp hm
      obtain ⟨d,hd,cap⟩ := capture hn hs prime hS hc' hpm
      have sub := block_composite hs hd
      have val : (mass C).factorization p = (mass (block S d)).factorization p := by
        unfold mass
        rw [Nat.factorization_prod_apply (fun x hx => by have := (facts (hc hx)).1; omega),
            Nat.factorization_prod_apply (fun x hx => by have := (facts (hc (sub hx))).1; omega)]
        symm
        apply sum_subset_zero_on_sdiff sub _ (fun _ _ => rfl)
        intro x hx
        obtain ⟨hC,hnB⟩ := mem_sdiff.mp hx
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdiv
        exact hnB (mem_filter.mpr ⟨(mem_filter.mp hC).1,cap x (mem_filter.mp hC).1 hdiv⟩)
      rw [val]
      exact (Nat.factorization_le_iff_dvd (mass_ne_zero (sub.trans hc)) nz').mpr (dvd_lcm hd) p
    · have nod : ¬p∣mass C := fun h => hd ((prime.prime.dvd_finsetProd_iff id).mp h)
      simp [Nat.factorization_eq_zero_of_not_dvd nod]
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

theorem factor_row {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hs : S⊆row n) :
    mass S = mass (S.filter Nat.Prime) * content n S := by
  rw [content_eq hn hs]; exact (prod_filter_mul_prod_filter_not S Nat.Prime id).symm

#print axioms factor_row
end LocalGoldbach.RowLCM
