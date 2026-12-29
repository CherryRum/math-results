import Conjectures.Goldbach.LocalLegendreDivisorReadout
import Conjectures.Goldbach.LocalLegendreThreeSlopeWindow

namespace LocalLegendre.LocalResidue
open Finset Polynomial ReverseMoments DivisorReadout TraceInterpolation

/-- Each exponent contributes at most the first power beyond the lower
endpoint. The finite image deduplicates numbers with several representations. -/
def powers (n K : ℕ) := ((Icc 2 K).image (LocalGoldbach.ThreeSlopeWindow.candidate n)).filter
  (fun m => m∈window n)

theorem powers_small (n K : ℕ) : (powers n K).card≤K :=
  (card_filter_le ..).trans (card_image_le.trans (by simp))

theorem power_mem_of_single_factor {n K m : ℕ} (hi : (n+1)^2≤2^K) (hm : m∈window n)
    (one : m.primeFactors.card=1) (comp : ¬m.Prime) : m∈powers n K := by
  obtain ⟨p,e,pp,ep,pe⟩ := (isPrimePow_nat_iff m).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr one)
  have e2 : 2≤e := by
    by_contra! low
    rw [show e=1 by omega,pow_one] at pe
    exact comp (pe ▸ pp)
  obtain ⟨l,u⟩ := mem_Ioc.mp hm
  have h : m<(n+1)^2 := by nlinarith only [u]
  have ek : e≤K := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    exact (Nat.pow_le_pow_left pp.two_le e).trans (pe ▸ h.le.trans hi)
  let c := Nat.nthRoot e (n^2)+1
  have lc : n^2<c^e := Nat.lt_pow_nthRoot_add_one ep.ne' _
  have cb : c≤p := (Nat.nthRoot_lt_iff ep.ne').mpr (pe ▸ l)
  have hc := (Nat.pow_le_pow_left cb e).trans_lt (pe ▸ h)
  have eq := LocalGoldbach.PrimitiveRoots.same_power_in_gap e2 lc hc (pe ▸ l) (pe ▸ h)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_Icc.mpr ⟨e2,ek⟩,by change c^e=m; rw [eq,pe]⟩,hm⟩

theorem not_prime_of_mem_powers {n K m : ℕ} (hm : m∈powers n K) : ¬m.Prime := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
  exact Nat.Prime.not_prime_pow (mem_Icc.mp he).1

/-- A character-free realization of the reciprocal amplitude. -/
def divisorBase (m : ℕ) := (m.divisors.filter Squarefree).card/2

theorem divisor_base {m : ℕ} (ml : 1 < m) : divisorBase m=base m := by
  have z := divisor_identity (by omega : m≠0) 1
  simp only [Nat.cast_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at z
  have eq : (m.divisors.filter Squarefree).card=2^m.primeFactors.card := by exact_mod_cast z
  have pos := card_pos.mpr (Nat.nonempty_primeFactors.mpr ml)
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp [divisorBase,eq,base,h,pow_succ]

/-- Uses floor differences at squarefree divisors. -/
noncomputable def raw (n d : ℕ) : ℤ := ∑ j∈range (d+1),
  (poly d).coeff j*2^(d-j)*delta n (2^j-1)

noncomputable def corrected (n d K : ℕ) : ℤ := raw n d-
  2^d*∑ m∈powers n K,weight d (divisorBase m)

private theorem atom {m j d : ℕ} (ml : 1 < m) (jd : j≤d) :
    (2:ℤ)^(d-j)*(1+((2^j-1:ℕ):ℤ))^m.primeFactors.card=2^d*(base m:ℤ)^j := by
  have two : 1+((2^j-1:ℕ):ℤ)=(2:ℤ)^j := by push_cast [Nat.one_le_two_pow]; ring
  have pos := card_pos.mpr (Nat.nonempty_primeFactors.mpr ml)
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [two,base,h,Nat.succ_sub_one,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,←pow_add,←pow_mul,←pow_add]
  congr 1
  rw [Nat.mul_comm k j,Nat.mul_succ]
  omega

theorem raw_eq {n : ℕ} (n2 : 2≤n) (d : ℕ) :
    raw n d=2^d*∑ m∈window n,weight d (base m) := by
  unfold raw
  simp_rw [delta_eq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have lo := (mem_Ioc.mp hm).1
  have ml : 1 < m := by nlinarith only [lo,n2,sq_nonneg (n-2:ℤ)]
  have eval : weight d (base m)=∑ j∈range (d+1),(poly d).coeff j*(base m:ℤ)^j := by
    rw [show weight d (base m)=(poly d).eval (base m:ℤ) by simp [poly,weight,eval_prod],eval_eq_sum_range]
    apply sum_subset (range_mono (Nat.succ_le_succ (poly_degree d)))
    intro j _ hj
    simp only [mem_range,not_lt] at hj
    simp [coeff_eq_zero_of_natDegree_lt (by have := poly_degree d; omega : (poly d).natDegree<j)]
  rw [eval,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mul_assoc,atom ml (by have := mem_range.mp hj; omega)]
  ring

theorem full_congruence {n K : ℕ} (n2 : 2≤n) (hi : (n+1)^2≤2^K) (d : ℕ) :
    corrected n d K ≡ 2^d*(scale d:ℤ)*RowDecoder.primeCount n [ZMOD (2:ℤ)^d*modulus d] := by
  classical
  let S := window n \ powers n K
  let F := S.filter Nat.Prime
  let w (m : ℕ) := weight d (base m)
  have root (m : ℕ) (hm : m∈window n) : 1 < m := by
    have := (mem_Ioc.mp hm).1; nlinarith only [this,n2,sq_nonneg (n-2:ℤ)]
  have sub : powers n K⊆window n := fun _ h => (mem_filter.mp h).2
  have eq : corrected n d K=2^d*∑ m∈S,w m := by
    rw [corrected,raw_eq n2]
    have changeBase := sum_congr (s₁:=powers n K) rfl (fun m hm => congrArg (fun y : ℕ => weight d y) (divisor_base (root m (sub hm))))
    rw [changeBase,←mul_sub]
    congr 1
    exact sub_eq_of_eq_add (sum_sdiff (f:=w) sub).symm
  have same : F=(Ioo (n^2) ((n+1)^2)).filter Nat.Prime := by
    ext m
    simp only [F,S,window,mem_filter,mem_sdiff,mem_Ioc,mem_Ioo]
    have bd : (n+1)^2=n^2+2*n+1 := by ring
    constructor
    · rintro ⟨⟨⟨l,h⟩,_⟩,p⟩; exact ⟨⟨l,by omega⟩,p⟩
    · rintro ⟨⟨l,h⟩,p⟩; exact ⟨⟨⟨l,by omega⟩,fun c => not_prime_of_mem_powers c p⟩,p⟩
  have primeSum : ∑ m∈F,w m=(scale d:ℤ)*RowDecoder.primeCount n := by
    calc _ = ∑ _m∈F,(scale d:ℤ) := sum_congr rfl (fun m hm => by
           have pp := (mem_filter.mp hm).2
           simpa [w,base,pp.primeFactors] using prime_weight d)
         _ = _ := by simp [same,RowDecoder.primeCount,mul_comm]
  have dv : (modulus d:ℤ)∣∑ m∈S \ F,w m := by
    apply dvd_sum
    intro m hm
    obtain ⟨hs,nf⟩ := mem_sdiff.mp hm
    obtain ⟨hw,no⟩ := mem_sdiff.mp hs
    have np : ¬m.Prime := fun pp => nf (mem_filter.mpr ⟨hs,pp⟩)
    have pos := card_pos.mpr (Nat.nonempty_primeFactors.mpr (root m hw))
    have ne : m.primeFactors.card≠1 := fun one => no (power_mem_of_single_factor hi hw one np)
    simpa only [w,base,Nat.cast_pow,Nat.cast_ofNat] using composite_weight (k:=m.primeFactors.card-1) (by omega) d
  obtain ⟨u,hu⟩ := dv
  have split := sum_sdiff (f:=w) (show F⊆S from filter_subset ..)
  rw [primeSum,hu] at split
  rw [eq,←split]
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-u,by ring⟩

#print axioms raw_eq
#print axioms full_congruence
end LocalLegendre.LocalResidue
