module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic

@[expose] public section
namespace LocalLegendre.EllipticCertificate
open WeierstrassCurve.Affine

def curve {R : Type*} [CommRing R] (A B : ℕ) : WeierstrassCurve.Affine R :=
  ⟨0,0,0,A,B⟩

abbrev XY := ℕ × ℕ
abbrev Steps := List (ℕ × XY)

/-- An affine doubling chain. A unit denominator at every step preserves the
tangent formula after reduction modulo every prime factor of m. -/
def valid (m A B : ℕ) (P : XY) : Steps → Bool
  | [] => decide (P.2=0 ∧ Nat.Coprime (3*P.1^2+A) m ∧
      P.2^2 ≡ P.1^3+A*P.1+B [MOD m])
  | (s,Q)::rest => decide (Nat.Coprime (2*P.2) m ∧
      P.2^2 ≡ P.1^3+A*P.1+B [MOD m] ∧ s*(2*P.2) ≡ 3*P.1^2+A [MOD m] ∧
      Q.1+2*P.1 ≡ s^2 [MOD m] ∧ Q.2+P.2+s*Q.1 ≡ s*P.1 [MOD m]) && valid m A B Q rest

theorem cast_eq {m q a b : ℕ} (d : q∣m) (h : a ≡ b [MOD m]) :
    (a:ZMod q)=(b:ZMod q) := (ZMod.natCast_eq_natCast_iff ..).mpr (h.of_dvd d)

theorem cast_unit {m q a : ℕ} [Fact q.Prime] (d : q∣m) (h : Nat.Coprime a m) :
    (a:ZMod q)≠0 := by
  intro z
  have dv := (ZMod.natCast_eq_zero_iff a q).mp z
  exact (Fact.out : q.Prime).not_dvd_one (h ▸ Nat.dvd_gcd dv d)

theorem elliptic_model {q A B : ℕ} [Fact q.Prime]
    (h : (16*(4*A^3+27*B^2)).Coprime q) : (curve (R:=ZMod q) A B).IsElliptic := by
  have nz := cast_unit (dvd_refl q) h
  push_cast at nz
  constructor
  apply isUnit_iff_ne_zero.mpr
  intro vanishes
  apply nz
  simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
    WeierstrassCurve.b₈,curve] at vanishes
  linear_combination -vanishes

theorem double_checked {m A B q s : ℕ} [Fact q.Prime] (d : q∣m) {P Q : XY}
    {ns : (curve (R:=ZMod q) A B).Nonsingular P.1 P.2}
    {nsQ : (curve (R:=ZMod q) A B).Nonsingular Q.1 Q.2}
    (unit : Nat.Coprime (2*P.2) m) (line : s*(2*P.2) ≡ 3*P.1^2+A [MOD m])
    (nextX : Q.1+2*P.1 ≡ s^2 [MOD m])
    (nextY : Q.2+P.2+s*Q.1 ≡ s*P.1 [MOD m]) :
    2 • Point.some _ _ ns = Point.some _ _ nsQ := by
  let W := curve (R:=ZMod q) A B
  have unit' := cast_unit d unit
  have line' := cast_eq d line
  have X' := cast_eq d nextX
  have Y' := cast_eq d nextY
  push_cast at unit' line' X' Y'
  have nonvert : (P.2:ZMod q) ≠ W.negY P.1 P.2 := by
    simp only [W,curve,negY,zero_mul,sub_zero]
    intro e; apply unit'; linear_combination sub_eq_zero.mpr e
  have slope : W.slope P.1 P.1 P.2 P.2=s := by
    rw [slope_of_Y_ne rfl nonvert]
    simp only [W,curve,negY,zero_mul,mul_zero,add_zero,sub_zero,sub_neg_eq_add]
    apply (div_eq_iff (by simpa [two_mul] using unit')).mpr
    linear_combination -line'
  change (curve (R:=ZMod q) A B).slope _ _ _ _ = _ at slope
  rw [two_nsmul,Point.add_self_of_Y_ne nonvert,Point.some.injEq]
  simp only [addY,negY,negAddY,addX]
  rw [slope]
  simp only [W,curve,zero_mul,add_zero,sub_zero]
  exact ⟨by linear_combination -X',by linear_combination -Y'+(s:ZMod q)*X'⟩

private theorem chain {m A B q : ℕ} [Fact q.Prime] (d : q∣m) (P : XY) (steps : Steps)
    (h : valid m A B P steps=true) :
    ∃ ns : (curve (R:=ZMod q) A B).Nonsingular P.1 P.2,
      let pt := Point.some _ _ ns
      2^steps.length • pt ≠ 0 ∧ 2^(steps.length+1) • pt=0 := by
  let W := curve (R:=ZMod q) A B
  have eqn (T : XY) (hh : T.2^2 ≡ T.1^3+A*T.1+B [MOD m]) :
      W.Equation T.1 T.2 := by
    rw [equation_iff]
    simpa [W,curve] using cast_eq d hh
  induction steps generalizing P with
  | nil =>
    obtain ⟨endY,unit,on⟩ := of_decide_eq_true h
    have unit' := cast_unit d unit
    push_cast at unit'
    have ns : W.Nonsingular P.1 P.2 := by
      rw [nonsingular_iff']; refine ⟨eqn P on,Or.inl ?_⟩
      intro he; apply unit'; simp only [W,curve,zero_mul,zero_sub] at he
      linear_combination -he
    refine ⟨ns,by simp,?_⟩
    simp only [List.length_nil,zero_add,pow_one,two_nsmul]
    apply Point.add_self_of_Y_eq
    simp [curve,endY]
  | cons step rest ih =>
    rcases step with ⟨s,Q⟩
    obtain ⟨tests,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨unit,on,line,nextX,nextY⟩ := of_decide_eq_true tests
    obtain ⟨nsQ,alive,dead⟩ := ih Q tail
    have unit' := cast_unit d unit
    push_cast at unit'
    have ns : W.Nonsingular P.1 P.2 := by
      rw [nonsingular_iff']; refine ⟨eqn P on,Or.inr ?_⟩
      simpa [W,curve] using unit'
    have twice := double_checked (ns:=ns) (nsQ:=nsQ) d unit line nextX nextY
    refine ⟨ns,?_,?_⟩
    · simpa only [List.length_cons,pow_succ (2:ℕ) rest.length,mul_smul,twice] using alive
    · rw [List.length_cons,pow_succ (2:ℕ) (rest.length+1),mul_smul,twice]; exact dead

/-- Every prime factor sees a point of the same exact order. -/
theorem order_for_factor {m A B q : ℕ} [Fact q.Prime] (d : q∣m) {P : XY} {steps : Steps}
    (h : valid m A B P steps=true) :
    ∃ pt : (curve (R:=ZMod q) A B).Point, addOrderOf pt=2^(steps.length+1) := by
  obtain ⟨ns,live,dead⟩ := chain d P steps h
  exact ⟨_,addOrderOf_eq_prime_pow live dead⟩

/-- For fixed x there are at most two ordinates. Encode which of y and -y
has the smaller least residue, reserving one extra code for infinity. -/
theorem card_bound (A B q : ℕ) [Fact q.Prime] :
    Finite (curve (R:=ZMod q) A B).Point ∧ Nat.card (curve (R:=ZMod q) A B).Point ≤ 2*q+1 := by
  let W := curve (R:=ZMod q) A B
  let code : W.Point → Option (ZMod q × Bool)
    | .zero => none
    | .some x y _ => some (x,decide (y.val ≤ (-y).val))
  have inj : Function.Injective code := by
    rintro ( _ | ⟨x,y,h⟩ ) ( _ | ⟨x',y',h'⟩ ) eq
    · rfl
    · contradiction
    · contradiction
    · obtain ⟨hx,tag⟩ := Prod.mk.inj (Option.some.inj eq)
      obtain he|he := (Point.X_eq_iff (h₁:=h) (h₂:=h')).mp hx
      · exact he
      rw [Point.neg_some,Point.some.injEq] at he
      have hy : y= -y' := by simpa [W,curve] using he.2
      change decide (y.val≤(-y).val)=decide (y'.val≤(-y').val) at tag
      rw [hy,neg_neg] at tag
      have yy : y=y' := by
        rw [hy]; apply ZMod.val_injective q
        by_cases e : (-y').val ≤ y'.val
        · simp [e] at tag; omega
        · simp [e] at tag; omega
      rw [Point.some.injEq]; exact ⟨hx,yy⟩
  refine ⟨Finite.of_injective code inj,?_⟩
  simpa [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_prod,ZMod.card,mul_comm]
    using Nat.card_le_card_of_injective code inj

/-- A checkable elliptic primality certificate using only the elementary
point-count bound, valid for arbitrary input m. -/
theorem prime_of_chain {m A B : ℕ} {P : XY} {steps : Steps} (two : 2≤m)
    (checked : valid m A B P steps=true) (size : 2*m.sqrt+1 < 2^(steps.length+1)) :
    m.Prime := by
  by_contra bad
  let q := m.minFac
  have : Fact q.Prime := ⟨Nat.minFac_prime (by omega)⟩
  obtain ⟨pt,order⟩ := order_for_factor (q:=q) (Nat.minFac_dvd m) checked
  obtain ⟨finite,cap⟩ := card_bound A B q
  have le : addOrderOf pt ≤ Nat.card (curve (R:=ZMod q) A B).Point := addOrderOf_le_card
  have qs : q≤m.sqrt := Nat.le_sqrt.mpr (by simpa only [q,pow_two] using Nat.minFac_sq_le_self (by omega) bad)
  rw [order] at le
  omega

#print axioms prime_of_chain
end LocalLegendre.EllipticCertificate
