import Conjectures.Goldbach.LocalLegendreRowDecoder

namespace LocalLegendre.ReverseMoments
open Finset Polynomial SquarefreeRow TraceLaplace TraceInterpolation
open RowDecoder (primeCount)

/-- Reciprocal of the Jacobi amplitude on the squarefree row. -/
def base (m : ℕ) := 2^(m.primeFactors.card-1)
def moment (n j : ℕ) : ℤ := ∑ m∈survivors n,(base m:ℤ)^j

theorem reciprocal {n m : ℕ} (n2 : 2≤n) (hm : m∈survivors n) :
    amplitude m*(base m:ℚ)=1 := by
  obtain ⟨ml,cp,sf⟩ := domain n2 hm
  have pos := card_pos.mpr (Nat.nonempty_primeFactors.mpr ml)
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [amplitude,squarefree_signal ml cp sf,Int.natAbs_pow,base,h]
  simp only [Nat.succ_sub_one,Nat.cast_pow,pow_succ]
  norm_num only [Int.natAbs_neg,show (-2:ℤ).natAbs=2 by decide,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  change 2/((2:ℚ)^k*2)*2^k=1
  field_simp

def bits (d : ℕ) := ∑ j∈range d,(j+1)
def modulus (d : ℕ) := 2^bits d

theorem bits_eq (d : ℕ) : bits d=d*(d+1)/2 := by
  have h := sum_range_id_mul_two (d+1)
  rw [sum_range_succ'] at h
  simp only [Nat.add_zero,Nat.succ_sub_one] at h
  unfold bits; rw [Nat.mul_comm d (d+1),←h]; omega

def weight (d : ℕ) (x : ℤ) := ∏ j∈range d,((2:ℤ)^(j+1)-x)
def score (n d : ℕ) : ℤ := ∑ m∈survivors n,weight d (base m)
noncomputable def poly (d : ℕ) : ℤ[X] := ∏ j∈range d,(C ((2:ℤ)^(j+1))-X)

theorem poly_degree (d : ℕ) : (poly d).natDegree≤d := by
  induction d with
  | zero => simp [poly]
  | succ d ih =>
    rw [poly,prod_range_succ]
    apply (natDegree_mul_le ..).trans
    change (poly d).natDegree + _ ≤ _
    have b : (C ((2:ℤ)^(d+1))-X).natDegree≤1 :=
      (natDegree_sub_le ..).trans (max_le (by simp) (by simp))
    omega

theorem samples (n d : ℕ) : score n d=∑ j∈range (d+1),(poly d).coeff j*moment n j := by
  have deg := poly_degree d
  have expand (m : ℕ) : weight d (base m)=∑ j∈range (d+1),(poly d).coeff j*(base m:ℤ)^j := by
    rw [show weight d (base m)=(poly d).eval (base m:ℤ) by simp [weight,poly,eval_prod],eval_eq_sum_range]
    apply sum_subset (range_mono (Nat.succ_le_succ deg))
    intro j _ hj
    simp only [mem_range,not_lt] at hj
    simp [coeff_eq_zero_of_natDegree_lt (by omega : (poly d).natDegree<j)]
  unfold score
  simp_rw [expand]
  rw [sum_comm]
  simp only [moment,mul_sum]

theorem prime_weight (d : ℕ) : weight d 1=scale d := by
  unfold weight scale
  push_cast [Nat.one_le_two_pow]
  rfl

/-- All deeper dyadic values are divisible by the product of the powers
of two; at shallower values one factor vanishes exactly. -/
theorem composite_weight {k : ℕ} (hk : 0<k) (d : ℕ) : (modulus d:ℤ)∣weight d (2^k) := by
  by_cases shallow : k≤d
  · have mem : k-1∈range d := mem_range.mpr (by omega)
    rw [weight,prod_eq_zero mem (by rw [show k-1+1=k by omega,sub_self])]
    exact dvd_zero _
  · have split : (modulus d:ℤ)=∏ j∈range d,(2:ℤ)^(j+1) := by simp [modulus,bits,Finset.prod_pow_eq_pow_sum]
    rw [split,weight]
    apply prod_dvd_prod_of_dvd
    intro i hi
    exact dvd_sub (dvd_refl _) (pow_dvd_pow _ (by have := mem_range.mp hi; omega))

theorem scale_coprime (d : ℕ) : (scale d).Coprime (modulus d) := by
  apply Nat.Coprime.pow_right
  apply Nat.coprime_two_right.mpr
  induction d with
  | zero => simp [scale]
  | succ d ih =>
    rw [scale,prod_range_succ]
    exact ih.mul (by rw [pow_succ]; exact ⟨2^d-1,by have := Nat.two_pow_pos d; omega⟩)

theorem score_congruence {n : ℕ} (n2 : 2≤n) (d : ℕ) :
    (modulus d:ℤ)∣score n d-(scale d:ℤ)*primeCount n := by
  classical
  let S := survivors n
  let F := S.filter Nat.Prime
  let w (m : ℕ) := weight d (base m)
  have eq : ∑ m∈F,w m=(scale d:ℤ)*primeCount n := by
    calc _ = ∑ _m∈F,(scale d:ℤ) := sum_congr rfl (fun m hm => by
           have pp := (mem_filter.mp hm).2
           simpa [w,base,pp.primeFactors] using prime_weight d)
         _ = _ := by simp [F,S,prime_survivors n2,primeCount,mul_comm]
  have all := sum_sdiff (f:=w) (show F⊆S from filter_subset ..)
  rw [eq] at all
  change (∑ m∈S \ F,w m)+_=score n d at all
  rw [←all,add_sub_cancel_right]
  apply Finset.dvd_sum
  intro m hm
  obtain ⟨hs,nf⟩ := mem_sdiff.mp hm
  have np : ¬m.Prime := fun pp => nf (mem_filter.mpr ⟨hs,pp⟩)
  obtain ⟨ml,cp,sf⟩ := domain n2 hs
  have pos := card_pos.mpr (Nat.nonempty_primeFactors.mpr ml)
  have k2 : 2 ≤ m.primeFactors.card := by
    by_contra! bad
    have one : m.primeFactors.card=1 := by omega
    have sig := squarefree_signal ml cp sf
    rw [one,pow_one] at sig
    exact np ((TwoHoles.prime_iff ml cp).2 sig)
  simpa only [w,base,Nat.cast_pow,Nat.cast_ofNat] using composite_weight (k:=m.primeFactors.card-1) (by omega) d

/-- Canonical representative computed solely from the reciprocal moments. -/
def residue (n d : ℕ) : ℤ := ((scale d).gcdA (modulus d)*score n d)%(modulus d:ℤ)

theorem residue_eq {n : ℕ} (n2 : 2≤n) (d : ℕ) :
    residue n d=(primeCount n:ℤ)%(modulus d:ℤ) := by
  obtain ⟨v,h⟩ := score_congruence n2 d
  have bez := Nat.gcd_eq_gcd_ab (scale d) (modulus d)
  rw [show (scale d).gcd (modulus d)=1 from scale_coprime d] at bez
  push_cast at bez
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(scale d).gcdA (modulus d)*v+
    (scale d).gcdB (modulus d)*primeCount n,?_⟩
  linear_combination -(scale d).gcdA (modulus d)*h + (primeCount n:ℤ)*bez

/-- Lift the known residue to the closest point of its arithmetic progression
to a rational estimate, with an integer floor (the shift can be negative). -/
def liftCount (r M : ℤ) (estimate : ℚ) : ℤ :=
  r+M*⌊(estimate-r)/M+1/2⌋

theorem lift_exact {p M : ℤ} (pos : 0<M) {r : ℤ} (hr : r=p%M) {x : ℚ}
    (near : |x-p|<(M:ℚ)/2) : liftCount r M x=p := by
  have id := Int.emod_add_mul_ediv p M
  rw [←hr] at id
  have rid := congrArg (fun y : ℤ => (y:ℚ)) id
  push_cast at rid
  have mp : 0<(M:ℚ) := by exact_mod_cast pos
  have q := abs_lt.mp near
  have fl : ⌊(x-(r:ℚ))/M+1/2⌋=p/M := by
    apply Int.floor_eq_iff.mpr
    constructor
    · have h : ((p/M:ℤ):ℚ)-1/2 ≤ (x-r)/M := (le_div_iff₀ mp).mpr (by nlinarith only [q.1,rid])
      linarith
    · have h : (x-r)/M < ((p/M:ℤ):ℚ)+1/2 := (div_lt_iff₀ mp).mpr (by nlinarith only [q.2,rid])
      linarith
  simpa only [liftCount,fl] using id

theorem mixed_eleven {n d : ℕ} (n2 : 2≤n)
    (room : 4*n+12<3*RowDecoder.gain*modulus d) :
    liftCount (residue n d) (modulus d) (RowDecoder.score n/RowDecoder.gain)=primeCount n := by
  apply lift_exact (by exact_mod_cast (show 0 < modulus d by unfold modulus; positivity)) (residue_eq n2 d)
  have g : 0<(RowDecoder.gain:ℚ) := by norm_num [RowDecoder.gain]
  have e := abs_le.mp (RowDecoder.error_bound n2)
  have r : 4*(n:ℚ)+12<3*RowDecoder.gain*modulus d := by exact_mod_cast room
  apply abs_lt.mpr
  constructor
  · have h : (primeCount n:ℚ)-(modulus d:ℚ)/2 < RowDecoder.score n/RowDecoder.gain :=
      (lt_div_iff₀ g).mpr (by nlinarith only [e.1,r])
    push_cast; linarith
  · have h : RowDecoder.score n/RowDecoder.gain < (primeCount n:ℚ)+(modulus d:ℚ)/2 :=
      (div_lt_iff₀ g).mpr (by nlinarith only [e.2,r])
    push_cast; linarith

theorem range_eleven {n : ℕ} (n2 : 2≤n) (hi : n≤8770893927940968549983328711531319787516) :
    liftCount (residue n 11) (modulus 11) (RowDecoder.score n/RowDecoder.gain)=primeCount n := by
  apply mixed_eleven n2
  have c : 3*RowDecoder.gain*modulus 11=35083575711763874199933314846125279150080 := by decide +kernel
  omega

#print axioms samples
#print axioms residue_eq
#print axioms range_eleven
end LocalLegendre.ReverseMoments
