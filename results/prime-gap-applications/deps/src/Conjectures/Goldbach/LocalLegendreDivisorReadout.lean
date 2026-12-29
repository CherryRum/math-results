import Conjectures.Goldbach.LocalLegendreReverseMoments

namespace LocalLegendre.DivisorReadout
open Finset ReverseMoments TraceInterpolation GaussianTangent

/-- Sum indexed by divisors, with only integer floors and squarefree weights.
No prime test is applied to entries of the target interval. -/
def floorSum (x k : ℕ) : ℤ :=
  ∑ d∈(Ioc 0 x).filter Squarefree, (k:ℤ)^d.primeFactors.card*(x/d:ℕ)

theorem divisor_identity {m : ℕ} (hm : m≠0) (k : ℕ) :
    ∑ d∈m.divisors.filter Squarefree,(k:ℤ)^d.primeFactors.card=(1+k:ℤ)^m.primeFactors.card := by
  rw [Nat.sum_divisors_filter_squarefree hm,Nat.factors_eq]
  have atSubset (t : Finset ℕ) (ht : t∈m.primeFactors.powerset) :
      (t.val.prod).primeFactors=t := by
    rw [t.prod_val,Function.id_def,Nat.primeFactors_prod]
    exact fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
  calc _ = ∑ t∈m.primeFactors.powerset, ∏ _p∈t,(k:ℤ) := by
           apply sum_congr rfl
           intro t ht; rw [atSubset t ht]; simp
       _ = _ := by rw [←prod_one_add]; simp

theorem prefix_eq (x k : ℕ) : floorSum x k=∑ m∈Ioc 0 x,(1+k:ℤ)^m.primeFactors.card := by
  classical
  let S := Ioc 0 x
  let D := S.filter Squarefree
  let w (d : ℕ) : ℤ := (k:ℤ)^d.primeFactors.card
  have counts (d : ℕ) : w d*(x/d:ℕ) = ∑ m∈S,if d∣m then w d else 0 := by
    rw [←sum_filter]
    simp [S,Nat.Ioc_filter_dvd_card_eq_div,mul_comm]
  change (∑ d∈D,w d*(x/d:ℕ))=_
  simp_rw [counts]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have rng := mem_Ioc.mp hm
  have eq : D.filter (·∣m)=m.divisors.filter Squarefree := by
    ext d
    simp only [D,S,mem_filter,mem_Ioc,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_,_⟩,sf⟩,dv⟩; exact ⟨⟨dv,rng.1.ne'⟩,sf⟩
    · rintro ⟨⟨dv,_⟩,sf⟩; exact ⟨⟨⟨Nat.pos_of_dvd_of_pos dv rng.1,(Nat.le_of_dvd rng.1 dv).trans rng.2⟩,sf⟩,dv⟩
  rw [←sum_filter,eq]
  exact divisor_identity rng.1.ne' k

def window (n : ℕ) := Ioc (n^2) (n^2+2*n)
def delta (n k : ℕ) := floorSum (n^2+2*n) k-floorSum (n^2) k

theorem delta_eq (n k : ℕ) : delta n k=∑ m∈window n,(1+k:ℤ)^m.primeFactors.card := by
  rw [delta,prefix_eq,prefix_eq,sub_eq_iff_eq_add]
  have eq := sum_Ioc_consecutive (f:=fun m : ℕ => (1+k:ℤ)^m.primeFactors.card)
    (Nat.zero_le (n^2)) (Nat.le_add_right (n^2) (2*n))
  simpa [window,add_comm] using eq.symm

/-- The observable at inverse orders one and two, with denominators cleared. -/
def eighthScore (n : ℕ) := delta n 3-12*delta n 1

def ppCount (n : ℕ) := ((window n).filter (fun m => m.primeFactors.card=1)).card
def extra (n : ℕ) := ((window n).filter (fun m => m.primeFactors.card=1 ∧ ¬m.Prime)).card

theorem pp_split (n : ℕ) : ppCount n=RowDecoder.primeCount n+extra n := by
  classical
  let S := (window n).filter (fun m => m.primeFactors.card=1)
  have eq := card_filter_add_card_filter_not (s:=S) Nat.Prime
  have primes : S.filter Nat.Prime=(Ioo (n^2) ((n+1)^2)).filter Nat.Prime := by
    ext m
    simp only [S,window,mem_filter,mem_Ioo,mem_Ioc]
    have bd : (n+1)^2=n^2+2*n+1 := by ring
    constructor
    · rintro ⟨⟨b,_⟩,p⟩; exact ⟨⟨b.1,by omega⟩,p⟩
    · rintro ⟨b,p⟩; exact ⟨⟨⟨b.1,by omega⟩,by simp [p.primeFactors]⟩,p⟩
  simpa [ppCount,primes,RowDecoder.primeCount,extra,S,filter_filter,and_assoc] using eq.symm

theorem extra_bound {n k : ℕ} (size : (n+1)^2≤2^k) : extra n≤k.primeCounting := by
  apply power_budget _ size
  intro m hm
  obtain ⟨b,one,np⟩ := mem_filter.mp hm
  obtain ⟨lo,hi⟩ := mem_Ioc.mp b
  obtain ⟨p,e,pp,ep,pe⟩ := (isPrimePow_nat_iff m).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr one)
  refine ⟨lo,by nlinarith only [hi],p,e,pp.two_le,?_,pe.symm⟩
  by_contra! low
  have : e=1 := by omega
  rw [this,pow_one] at pe
  exact np (pe ▸ pp)

theorem local_eighth {m : ℕ} (ml : 1 < m) :
    (4:ℤ)^m.primeFactors.card-12*2^m.primeFactors.card ≡
    (if m.primeFactors.card=1 then 12 else 0) [ZMOD 32] := by
  have pos := card_pos.mpr (Nat.nonempty_primeFactors.mpr ml)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [hk]
  cases k with
  | zero => decide
  | succ k =>
    rw [ite_eq_right (by omega)]
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        apply Int.modEq_zero_iff_dvd.mpr
        simp only [pow_succ]
        exact ⟨8*4^k-6*2^k,by ring⟩

/-- For the full square row the floor-sum gives the prime-power count
modulo eight, including the explicitly bounded proper-power correction. -/
theorem eighth_congruence {n : ℕ} (n2 : 2≤n) :
    eighthScore n ≡ 12*(RowDecoder.primeCount n+extra n:ℕ) [ZMOD 32] := by
  have h : (∑ m∈window n,((4:ℤ)^m.primeFactors.card-12*2^m.primeFactors.card)) ≡
      ∑ m∈window n,(if m.primeFactors.card=1 then 12 else 0) [ZMOD 32] := by
    apply Int.ModEq.sum
    intro m hm
    have lo := (mem_Ioc.mp hm).1
    exact local_eighth (by nlinarith only [lo,n2,sq_nonneg (n-2:ℤ)])
  rw [←sum_filter] at h
  simp only [sum_const,nsmul_eq_mul] at h
  rw [eighthScore,delta_eq,delta_eq,←pp_split]
  norm_num only [Nat.cast_ofNat,show (1:ℤ)+3=4 by decide,show (1:ℤ)+1=2 by decide]
  rw [sum_sub_distrib,←mul_sum] at h
  simpa [ppCount,mul_comm (12:ℤ)] using h

#print axioms extra_bound
#print axioms eighth_congruence
end LocalLegendre.DivisorReadout
