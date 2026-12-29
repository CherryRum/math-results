module

public import Conjectures.Goldbach.LocalLegendreFactorVariance

@[expose] public section
namespace LocalLegendre.SquareDivisorTail
open Finset FactorVariance

/-- Numbers between the squares admitting a square divisor with root > z.
The root need not be prime. The window contains only positive integers. -/
def tail (n z : ℕ) := (window n).filter fun m =>
  ∃ d∈Ioc z (n+1), d^2∣m

/-- Scaling the squares by any positive cofactor preserves the property
that an open interval between consecutive squares meets at most one. -/
theorem one_per_cofactor {n k i j : ℕ}
    (a : k*i^2∈window n) (b : k*j^2∈window n) : i=j := by
  rw [window_eq] at a b
  obtain ⟨ai,bi⟩ := mem_Ioo.mp a
  obtain ⟨aj,bj⟩ := mem_Ioo.mp b
  have sep (v w : ℕ) (lo : n^2<k*v^2) (hi : k*w^2<(n+1)^2) : ¬v<w := by
    intro vw
    have le : k*v^2≤(k*v)^2 := by
      rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2≠0) k)
    have nv : n<k*v := by
      by_contra! h
      exact lo.not_ge (le.trans (Nat.pow_le_pow_left h 2))
    have step := Nat.mul_le_mul_left k (Nat.pow_le_pow_left (show v+1≤w by omega) 2)
    nlinarith only [step,lo,hi,nv]
  exact le_antisymm (le_of_not_gt (sep j i aj bi)) (le_of_not_gt (sep i j ai bj))

private theorem root_count {n B : ℕ} (cut : (n+1)^2≤B^3) :
    (tail n B).card≤B := by
  let K := Icc 1 B
  let pieces (k : ℕ) := (window n) ∩ (Ioc B (n+1)).image (fun d => k*d^2)
  have cover : tail n B⊆K.biUnion pieces := by
    intro m hm
    obtain ⟨row,d,hd,k,hk⟩ := mem_filter.mp hm
    have band := mem_Ioo.mp (window_eq n ▸ row)
    have dp := (mem_Ioc.mp hd).1
    have kpos : 0<k := by
      by_contra! h
      rw [show k=0 by omega,mul_zero] at hk
      omega
    have small : k≤B := by
      by_contra! above
      have v := Nat.mul_le_mul (Nat.pow_le_pow_left dp.le 2) above.le
      change B^2*B≤d^2*k at v
      change B^3≤d^2*k at v; omega
    exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨kpos,small⟩,mem_inter.mpr ⟨row,mem_image.mpr ⟨d,hd,by simpa [mul_comm] using hk.symm⟩⟩⟩
  have one (k : ℕ) (_ : k∈K) : (pieces k).card≤1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ra,da⟩ := mem_inter.mp ha
    obtain ⟨rb,db⟩ := mem_inter.mp hb
    obtain ⟨d,_,hda⟩ := mem_image.mp da
    obtain ⟨e,_,heb⟩ := mem_image.mp db
    subst a; subst b
    rw [one_per_cofactor ra rb]
  calc _ ≤ (K.biUnion pieces).card := card_le_card cover
       _ ≤ ∑ k∈K,(pieces k).card := card_biUnion_le
       _ ≤ ∑ _k∈K,1 := sum_le_sum one
       _ = _ := by simp [K]

/-- Splitting at B costs B small-root roundings and at most B large-root
cofactors. The main term telescopes, with no arithmetic-distribution input. -/
theorem bound {n z B : ℕ} (zp : 0<z) (cut : (n+1)^2≤B^3) :
    ((tail n z).card:ℚ)≤2*n/z+2*B := by
  let F (d : ℕ) := (window n).filter (d^2∣·)
  let D := Ioc z B
  have cover : tail n z ⊆ D.biUnion F ∪ tail n B := by
    intro m hm
    obtain ⟨w,d,hd,dv⟩ := mem_filter.mp hm
    by_cases small : d≤B
    · exact mem_union_left _ (mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,small⟩,mem_filter.mpr ⟨w,dv⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨w,d,mem_Ioc.mpr ⟨by omega,(mem_Ioc.mp hd).2⟩,dv⟩)
  have count (d : ℕ) (hd : d∈D) : ((F d).card:ℚ)≤
      2*n*(1/((d-1:ℕ):ℚ)-1/(d:ℚ))+1 := by
    have dd := (mem_Ioc.mp hd).1
    have dp : 0<d := by omega
    have h := (abs_le.mp (SquarefreeRow.multiple_error (Nat.le_add_right (n^2) (2*n))
      (show 0<d^2 by positivity))).2
    change ((F d).card:ℚ)-(_-_)/_≤1 at h
    push_cast at h
    have v : (1:ℚ)/(d:ℚ)^2≤1/((d-1:ℕ):ℚ)-1/d := by
      have big : (1:ℚ)<d := by exact_mod_cast (show 1<d by omega)
      rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
      field_simp
      nlinarith
    have mul := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤2*n by positivity)
    ring_nf at h mul ⊢
    linarith
  have cost : ∑ d∈D,(1/((d-1:ℕ):ℚ)-1/(d:ℚ))≤1/(z:ℚ) := by
    by_cases ord : z≤B
    · have eq (t : ℕ) (ht : z≤t) :
          ∑ d∈Ioc z t,(1/((d-1:ℕ):ℚ)-1/(d:ℚ))=1/(z:ℚ)-1/t := by
        induction t,ht using Nat.le_induction with
        | base => simp
        | succ t ht ih => rw [sum_Ioc_succ_top ht,ih]; simp only [Nat.add_sub_cancel]; ring
      exact (eq B ord).le.trans (sub_le_self _ (by positivity))
    · have empty : D=∅ := Ioc_eq_empty (by omega)
      rw [empty,sum_empty]; positivity
  have natc := (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add card_biUnion_le (root_count cut)))
  have ratc : ((tail n z).card:ℚ)≤ (∑ d∈D,((F d).card:ℚ))+B := by exact_mod_cast natc
  have c := sum_le_sum count
  rw [sum_add_distrib,←mul_sum] at c
  have sz : (D.card:ℚ)≤B := by exact_mod_cast (show D.card≤B by simp [D])
  have prod := mul_le_mul_of_nonneg_left cost (show (0:ℚ)≤2*n by positivity)
  simp only [sum_const,nsmul_eq_mul,mul_one] at c
  linarith only [ratc,c,prod,sz,show 2*(n:ℚ)/z=2*n*(1/z) by ring]

#print axioms bound
end LocalLegendre.SquareDivisorTail
