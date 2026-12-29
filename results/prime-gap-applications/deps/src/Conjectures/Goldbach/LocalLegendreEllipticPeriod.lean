module

public import Conjectures.Goldbach.LocalLegendreEllipticCertificate

@[expose] public section
namespace LocalLegendre.EllipticCertificate
open WeierstrassCurve.Affine

/-- A secant includes the inverse of the difference of abscissas. -/
structure Chord where
  slope : ℕ
  inverse : ℕ
  next : XY

def good (m A B : ℕ) (P : XY) : Bool :=
  decide (Nat.Coprime (2*P.2) m ∧ P.2^2 ≡ P.1^3+A*P.1+B [MOD m])

/-- Repeatedly add the fixed point P, starting off its cyclic subgroup.
Returning to the start certifies a period with only ordinary secants. -/
def walk (m A B : ℕ) (P start current : XY) : List Chord → Bool
  | [] => decide (current=start)
  | c::rest => good m A B c.next && decide (
      c.inverse*current.1 ≡ c.inverse*P.1+1 [MOD m] ∧
      c.slope*current.1+P.2 ≡ c.slope*P.1+current.2 [MOD m] ∧
      c.next.1+current.1+P.1 ≡ c.slope^2 [MOD m] ∧
      c.next.2+current.2+c.slope*c.next.1 ≡ c.slope*current.1 [MOD m]) &&
      walk m A B P start c.next rest

theorem smooth {m A B q : ℕ} [Fact q.Prime] (d : q∣m) {P : XY}
    (ok : good m A B P=true) : (curve (R:=ZMod q) A B).Nonsingular P.1 P.2 := by
  obtain ⟨u,e⟩ := of_decide_eq_true ok
  rw [nonsingular_iff',equation_iff]
  constructor
  · simpa [curve] using cast_eq d e
  · exact Or.inr (by simpa [curve] using cast_unit d u)

theorem chord_checked {m A B q : ℕ} [Fact q.Prime] (d : q∣m) {P U : XY} {c : Chord}
    {pu : (curve (R:=ZMod q) A B).Nonsingular P.1 P.2}
    {uu : (curve (R:=ZMod q) A B).Nonsingular U.1 U.2}
    {nu : (curve (R:=ZMod q) A B).Nonsingular c.next.1 c.next.2}
    (tests : c.inverse*U.1 ≡ c.inverse*P.1+1 [MOD m] ∧
      c.slope*U.1+P.2 ≡ c.slope*P.1+U.2 [MOD m] ∧
      c.next.1+U.1+P.1 ≡ c.slope^2 [MOD m] ∧
      c.next.2+U.2+c.slope*c.next.1 ≡ c.slope*U.1 [MOD m]) :
    Point.some _ _ uu + Point.some _ _ pu = Point.some _ _ nu := by
  obtain ⟨inv,sec,xcoord,ycoord⟩ := tests
  have inv' := cast_eq d inv
  have sec' := cast_eq d sec
  have xx := cast_eq d xcoord
  have yy := cast_eq d ycoord
  push_cast at inv' sec' xx yy
  have distinct : (U.1:ZMod q)≠P.1 := by
    intro eq; rw [eq] at inv'; simp at inv'
  have sl : (curve (R:=ZMod q) A B).slope U.1 P.1 U.2 P.2=c.slope := by
    rw [slope_of_X_ne distinct]
    apply (div_eq_iff (sub_ne_zero.mpr distinct)).mpr
    linear_combination -sec'
  rw [Point.add_of_X_ne distinct,Point.some.injEq]
  simp only [addY,negY,negAddY,addX]
  rw [sl]
  simp only [curve,zero_mul,sub_zero,add_zero]
  exact ⟨by linear_combination -xx,by linear_combination -yy+(c.slope:ZMod q)*xx⟩

theorem order_from_walk {m A B q : ℕ} [Fact q.Prime] (d : q∣m) {P S : XY}
    {steps : List Chord} (prime : steps.length.Prime) (pg : good m A B P=true)
    (sg : good m A B S=true) (cycle : walk m A B P S S steps=true) :
    ∃ pt : (curve (R:=ZMod q) A B).Point, addOrderOf pt=steps.length := by
  let W := curve (R:=ZMod q) A B
  let pt : W.Point := Point.some _ _ (smooth d pg)
  let start : W.Point := Point.some _ _ (smooth d sg)
  have follow (rest : List Chord) (U : XY) (ug : good m A B U=true)
      (tail : walk m A B P S U rest=true) :
      Point.some _ _ (smooth d ug) + rest.length • pt = start := by
    induction rest generalizing U with
    | nil =>
      obtain rfl := of_decide_eq_true tail
      simp [start]
    | cons c cs ih =>
      obtain ⟨row,tail⟩ := Bool.and_eq_true_iff.mp tail
      obtain ⟨ng,tests⟩ := Bool.and_eq_true_iff.mp row
      have next : Point.some _ _ (smooth d ug) + pt = Point.some _ _ (smooth d ng) :=
        chord_checked d (of_decide_eq_true tests)
      rw [List.length_cons,succ_nsmul',←add_assoc,next]
      exact ih _ ng tail
  have period : steps.length • pt=0 := by
    have eq := follow steps S sg cycle
    change start+steps.length • pt=start at eq
    exact add_eq_left.mp eq
  have : Fact steps.length.Prime := ⟨prime⟩
  exact ⟨pt,addOrderOf_eq_prime period (by simp [pt])⟩

theorem prime_of_orders {m A B r t : ℕ} (two : 2≤m) (cop : r.Coprime t)
    (size : 2*m.sqrt+1 < r*t)
    (cert : ∀ q : ℕ, [Fact q.Prime] → q∣m →
      ∃ p v : (curve (R:=ZMod q) A B).Point, addOrderOf p=r ∧ addOrderOf v=t) :
    m.Prime := by
  by_contra bad
  let q := m.minFac
  have : Fact q.Prime := ⟨Nat.minFac_prime (by omega)⟩
  obtain ⟨finite,cap⟩ := card_bound A B q
  obtain ⟨p,v,po,vo⟩ := cert q (Nat.minFac_dvd m)
  have d1 := addOrderOf_dvd_natCard p
  have d2 := addOrderOf_dvd_natCard v
  rw [po] at d1; rw [vo] at d2
  have le := Nat.le_of_dvd (Nat.card_pos (α:=(curve (R:=ZMod q) A B).Point)) (cop.mul_dvd_of_dvd_of_dvd d1 d2)
  have qs : q≤m.sqrt := Nat.le_sqrt.mpr (by simpa only [q,pow_two] using Nat.minFac_sq_le_self (by omega) bad)
  omega

/-- A shorter doubling chain and a coprime period on the same curve can
jointly cross the point-count threshold. -/
theorem prime_of_chain_and_walk {m A B : ℕ} {P U S : XY} {steps : Steps} {cs : List Chord}
    (two : 2≤m) (check : valid m A B P steps=true) (prime : cs.length.Prime)
    (pg : good m A B U=true) (sg : good m A B S=true) (cycle : walk m A B U S S cs=true)
    (cop : (2^(steps.length+1)).Coprime cs.length)
    (size : 2*m.sqrt+1 < 2^(steps.length+1)*cs.length) : m.Prime := by
  apply prime_of_orders (A:=A) (B:=B) two cop size
  intro q _ d
  obtain ⟨p,po⟩ := order_for_factor d check
  obtain ⟨v,vo⟩ := order_from_walk d prime pg sg cycle
  exact ⟨p,v,po,vo⟩

#print axioms prime_of_chain_and_walk
end LocalLegendre.EllipticCertificate
