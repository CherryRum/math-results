module

public import Conjectures.Goldbach.LocalLegendreQuarticMoment
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section
namespace LocalLegendre.QuarticOrders
open QuarticMoment EllipticCertificate Finset

private theorem aligned {p : ℕ} (pp : p.Prime) {a b x y : ℤ}
    (ab : a^2+b^2=p) (xy : x^2+y^2=p) (dot : (p:ℤ)∣a*x+b*y) :
    a=y ∨ a= -y ∨ b=y ∨ b= -y := by
  have prime : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have pos : (0:ℤ)<p := by exact_mod_cast pp.pos
  have prod : (a*x+b*y)^2+(a*y-b*x)^2=(p:ℤ)^2 := by
    calc _ = (a^2+b^2)*(x^2+y^2) := by ring
         _ = _ := by rw [ab,xy,pow_two]
  have cross : (p:ℤ)∣a*y-b*x := prime.dvd_of_dvd_pow (n:=2)
    (((dvd_add_right (dvd_pow dot (by decide : 2≠0))).mp (prod ▸ dvd_pow_self _ (by decide : 2≠0))))
  obtain ⟨u,hu⟩ := dot
  obtain ⟨v,hv⟩ := cross
  rw [hu,hv,mul_pow,mul_pow,←mul_add] at prod
  have one : u^2+v^2=1 := mul_left_cancel₀ (pow_ne_zero 2 pos.ne') (by simpa only [mul_one] using prod : (p:ℤ)^2*(u^2+v^2)=p^2*1)
  have formA : a=x*u+y*v := mul_left_cancel₀ pos.ne' (by
    linear_combination x*hu + y*hv - a*xy)
  have formB : b=y*u-x*v := mul_left_cancel₀ pos.ne' (by
    linear_combination y*hu - x*hv - b*xy)
  have ub : -1≤u ∧ u≤1 := by constructor <;> nlinarith [sq_nonneg v,sq_nonneg (u+1),sq_nonneg (u-1)]
  have vb : -1≤v ∧ v≤1 := by constructor <;> nlinarith [sq_nonneg u,sq_nonneg (v+1),sq_nonneg (v-1)]
  obtain ⟨_,_⟩ := ub
  obtain ⟨_,_⟩ := vb
  interval_cases u <;> interval_cases v <;> simp_all

private theorem unique_leg {p : ℕ} (pp : p.Prime) {a b x y : ℤ}
    (ab : a^2+b^2=p) (xy : x^2+y^2=p) :
    a=y ∨ a= -y ∨ b=y ∨ b= -y := by
  have prime : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have dv : (p:ℤ)∣(a*x+b*y)*(a*x-b*y) := by
    refine ⟨a^2-y^2,?_⟩
    linear_combination a^2*xy - y^2*ab
  rcases prime.dvd_mul.mp dv with plus|minus
  · exact aligned pp ab xy plus
  · have e := aligned (b:= -b) pp (by simpa using ab) xy (by simpa [sub_eq_add_neg] using minus)
    grind

/-- For any given non-square g the four enumerated coefficients include
a twist whose point count is the norm of n+i(h+1). -/
theorem four_coefficients {p n h : ℕ} [Fact p.Prime] (odd : p≠2) (form : n^2+h^2=p)
    {g : ZMod p} (ng : quadraticChar (ZMod p) g= -1) :
    ∃ a∈({1,g,g^2,g^3} : Finset (ZMod p)), a≠0 ∧ excess a=2*(h:ℤ) := by
  have pp : p.Prime := Fact.out
  have ch : ringChar (ZMod p)≠2 := by rwa [ZMod.ringChar_zmod_n]
  have eq : (n:ℤ)^2+(h:ℤ)^2=p := by exact_mod_cast form
  have parity := pp.eq_two_or_odd.resolve_left odd
  have pm : p%4=1 := by have := Int.sq_emod_four (n:ℤ); have := Int.sq_emod_four (h:ℤ); omega
  have minus : quadraticChar (ZMod p) (-1)=1 := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (FiniteField.isSquare_neg_one_iff.mpr (by simp [pm]))
  let X := excess (1:ZMod p)
  let Y := excess g
  have circle : X^2+Y^2=4*(p:ℤ) := pair_squares ch minus ng
  have remX := Int.sq_emod_four X
  have remY := Int.sq_emod_four Y
  have xx : X=2*(X/2) := by omega
  have yy : Y=2*(Y/2) := by omega
  have small : (X/2)^2+(Y/2)^2=(p:ℤ) := by
    nlinarith only [circle,congrArg (·^2) xx,congrArg (·^2) yy]
  have gn : g≠0 := by rintro rfl; simp at ng
  have negX : excess (g^2)= -X := by simpa [ng,X] using change_scale 1 g gn
  have negY : excess (g^3)= -Y := by
    simpa [show g^3=g*g^2 by ring,ng,Y] using change_scale g g gn
  rcases unique_leg pp small eq with l|l|l|l
  · exact ⟨1,by simp,one_ne_zero,by change X=_; omega⟩
  · exact ⟨g^2,by simp,pow_ne_zero _ gn,by rw [negX]; omega⟩
  · exact ⟨g,by simp,gn,by change Y=_; omega⟩
  · exact ⟨g^3,by simp,pow_ne_zero _ gn,by rw [negY]; omega⟩

theorem smooth_twist {p : ℕ} [Fact p.Prime] (odd : p≠2) {a : ZMod p} (an : a≠0) :
    (curve (R:=ZMod p) a.val 0).IsElliptic := by
  have pp : p.Prime := Fact.out
  have two : ¬p∣2 := fun dv => odd (((Nat.dvd_prime Nat.prime_two).mp dv).resolve_left pp.ne_one)
  have az : ¬p∣a.val := fun dv => an (by simpa using (ZMod.natCast_eq_zero_iff ..).mpr dv)
  apply elliptic_model
  apply (pp.coprime_iff_not_dvd.mpr ?_).symm
  norm_num only [zero_pow,Nat.reduceMul,mul_zero,add_zero]
  rw [show 16*(4*a.val^3)=2^6*a.val^3 by ring]
  exact fun dv => (pp.dvd_mul.mp dv).elim (fun e => two (pp.dvd_of_dvd_pow e)) (fun e => az (pp.dvd_of_dvd_pow e))

theorem twist_count {p : ℕ} [Fact p.Prime] (odd : p≠2) {a : ZMod p} (an : a≠0) :
    (Nat.card (curve (R:=ZMod p) a.val 0).Point : ℤ) = p+1+excess a := by
  let _ := smooth_twist odd an
  have count := quartic_point_count (A:=a.val) odd
  have point (x : ZMod p) : x^3+(a.val:ZMod p)*x=x*(x^2+a) := by rw [ZMod.natCast_zmod_val]; ring
  simp_rw [point,map_mul] at count
  rw [sum_add_distrib,show (∑ x : ZMod p,quadraticChar (ZMod p) x*quadraticChar (ZMod p) (x^2+a))=excess a from rfl] at count
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at count
  linarith only [count]

/-- For every odd prime norm a smooth j=1728 model realizes the *whole*
adjacent norm as its group order. All its prime divisors occur as point orders
on that same model. -/
theorem adjacent_order {p n h : ℕ} [Fact p.Prime] (odd : p≠2) (form : n^2+h^2=p)
    {g : ZMod p} (ng : quadraticChar (ZMod p) g= -1) :
    ∃ a∈({1,g,g^2,g^3} : Finset (ZMod p)),
      (curve (R:=ZMod p) a.val 0).IsElliptic ∧
      Nat.card (curve (R:=ZMod p) a.val 0).Point=n^2+(h+1)^2 ∧
      ∀ r : ℕ, r.Prime → r∣n^2+(h+1)^2 →
        ∃ P : (curve (R:=ZMod p) a.val 0).Point, addOrderOf P=r := by
  classical
  obtain ⟨a,mem,an,tr⟩ := four_coefficients odd form ng
  have smooth := smooth_twist odd an
  have count := twist_count odd an
  rw [tr] at count
  have sz : Nat.card (curve (R:=ZMod p) a.val 0).Point=n^2+(h+1)^2 := by
    have f : (n:ℤ)^2+(h:ℤ)^2=p := by exact_mod_cast form
    exact_mod_cast (show (Nat.card (curve (R:=ZMod p) a.val 0).Point:ℤ)=(n:ℤ)^2+((h:ℤ)+1)^2 by nlinarith only [count,f])
  refine ⟨a,mem,smooth,sz,?_⟩
  intro r rp dr
  let _ : Fact r.Prime := ⟨rp⟩
  have finite := (card_bound a.val 0 p).1
  exact exists_prime_addOrderOf_dvd_card' r (sz ▸ dr)

/-- On the fixed curve y²=x³+x, the absolute excess selects the odd leg
of a prime sum of squares. No twist search is required for this trace. -/
theorem fixed_trace {p n h : ℕ} [Fact p.Prime] (odd : p≠2) (form : n^2+h^2=p)
    (ho : Odd h) : (excess (1:ZMod p)).natAbs=2*h := by
  have pp : p.Prime := Fact.out
  have ch : ringChar (ZMod p)≠2 := by rwa [ZMod.ringChar_zmod_n]
  have eq : (n:ℤ)^2+(h:ℤ)^2=p := by exact_mod_cast form
  have parity := pp.eq_two_or_odd.resolve_left odd
  have pm : p%4=1 := by have := Int.sq_emod_four (n:ℤ); have := Int.sq_emod_four (h:ℤ); omega
  have ms : IsSquare (-1:ZMod p) := FiniteField.isSquare_neg_one_iff.mpr (by simp [pm])
  have one := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr ms
  obtain ⟨g,ng⟩ := quadraticChar_exists_neg_one ch
  have gn : g≠0 := by rintro rfl; simp at ng
  let _ := smooth_twist odd gn
  have neg : ¬IsSquare (-(g.val:ZMod p)) := quadraticChar_neg_one_iff_not_isSquare.mp (by
    rw [ZMod.natCast_zmod_val,←neg_one_mul g,map_mul,one,one_mul,ng])
  have cm := quartic_card (A:=g.val) odd ms neg
  have count := twist_count odd gn
  have evenTrace : excess g%4=0 := by omega
  obtain ⟨a,mem,_,tr⟩ := four_coefficients odd form ng
  simp only [mem_insert,mem_singleton] at mem
  have nx : excess (g^2)= -excess (1:ZMod p) := by simpa [ng] using change_scale 1 g gn
  have ny : excess (g^3)= -excess g := by simpa [show g^3=g*g^2 by ring,ng] using change_scale g g gn
  have choices : excess (1:ZMod p)=2*(h:ℤ) ∨ excess (1:ZMod p)= -(2*(h:ℤ)) := by
    obtain ⟨k,hk⟩ := ho
    rcases mem with rfl|rfl|rfl|rfl
    · exact Or.inl tr
    · omega
    · rw [nx] at tr; omega
    · rw [ny] at tr; omega
  rcases choices with e|e <;> simp [e,Int.natAbs_mul]

#print axioms fixed_trace
#print axioms four_coefficients
#print axioms adjacent_order
end LocalLegendre.QuarticOrders
