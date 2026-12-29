module

public import Conjectures.Goldbach.LocalLegendreEllipticPeriod

@[expose] public section
namespace LocalLegendre.EllipticCertificate
open WeierstrassCurve.Affine

inductive Move
  | double (slope : ℕ) (next : XY)
  | add (chord : Chord)

/-- The trace must end at -P after exactly r-1 multiples of P. Binary
expansion uses at most twice the bit length of r many group operations. -/
def binaryCheck (m A B r : ℕ) (P U : XY) (k : ℕ) : List Move → Bool
  | [] => decide (k+1=r ∧ U.1=P.1 ∧ U.2+P.2 ≡ 0 [MOD m])
  | .double s Q::rest => good m A B Q && decide (
      Nat.Coprime (2*U.2) m ∧ s*(2*U.2) ≡ 3*U.1^2+A [MOD m] ∧
      Q.1+2*U.1 ≡ s^2 [MOD m] ∧ Q.2+U.2+s*Q.1 ≡ s*U.1 [MOD m]) &&
      binaryCheck m A B r P Q (2*k) rest
  | .add c::rest => good m A B c.next && decide (
      c.inverse*U.1 ≡ c.inverse*P.1+1 [MOD m] ∧
      c.slope*U.1+P.2 ≡ c.slope*P.1+U.2 [MOD m] ∧
      c.next.1+U.1+P.1 ≡ c.slope^2 [MOD m] ∧
      c.next.2+U.2+c.slope*c.next.1 ≡ c.slope*U.1 [MOD m]) &&
      binaryCheck m A B r P c.next (k+1) rest

theorem order_from_binary {m A B q r : ℕ} [Fact q.Prime] (d : q∣m) {P : XY}
    (rp : r.Prime) (pg : good m A B P=true) {ops : List Move}
    (verified : binaryCheck m A B r P P 1 ops=true) :
    ∃ pt : (curve (R:=ZMod q) A B).Point, addOrderOf pt=r := by
  let pt := Point.some _ _ (smooth d pg)
  have follow (ops : List Move) (k : ℕ) (U : XY) (ug : good m A B U=true)
      (eq : k • pt=Point.some _ _ (smooth d ug)) (h : binaryCheck m A B r P U k ops=true) :
      r • pt=0 := by
    induction ops generalizing k U with
    | nil =>
      obtain ⟨last,hx,hy⟩ := of_decide_eq_true h
      have inv := cast_eq d hy
      push_cast at inv
      rw [←last,succ_nsmul,eq]
      apply Point.add_of_Y_eq (by rw [hx])
      simpa [curve] using eq_neg_of_add_eq_zero_left inv
    | cons op ops ih =>
      cases op with
      | double s Q =>
        obtain ⟨row,tail⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨ng,tests⟩ := Bool.and_eq_true_iff.mp row
        obtain ⟨unit,line,x,y⟩ := of_decide_eq_true tests
        apply ih (2*k) Q ng _ tail
        rw [mul_smul,eq]
        exact double_checked d unit line x y
      | add c =>
        obtain ⟨row,tail⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨ng,tests⟩ := Bool.and_eq_true_iff.mp row
        apply ih (k+1) c.next ng _ tail
        rw [succ_nsmul,eq]
        exact chord_checked d (of_decide_eq_true tests)
  have : Fact r.Prime := ⟨rp⟩
  exact ⟨pt,addOrderOf_eq_prime (follow ops 1 P pg (one_nsmul _) verified) (by simp [pt])⟩

theorem prime_of_chain_and_binary {m A B r : ℕ} {P U : XY} {steps : Steps} {ops : List Move}
    (two : 2≤m) (ch : valid m A B P steps=true) (rp : r.Prime) (pg : good m A B U=true)
    (oddChain : binaryCheck m A B r U U 1 ops=true)
    (cop : (2^(steps.length+1)).Coprime r) (size : 2*m.sqrt+1 < 2^(steps.length+1)*r) :
    m.Prime := by
  apply prime_of_orders (A:=A) (B:=B) two cop size
  intro q _ d
  obtain ⟨p,po⟩ := order_for_factor d ch
  obtain ⟨v,vo⟩ := order_from_binary d rp pg oddChain
  exact ⟨p,v,po,vo⟩

#print axioms prime_of_chain_and_binary
end LocalLegendre.EllipticCertificate
