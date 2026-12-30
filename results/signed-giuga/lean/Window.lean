import ConjectureLab.LehmerTotient.InverseGraph
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
For a fixed divisor D, the same translation works for all completions.
No primality or distribution hypothesis is needed for this algebraic step.
-/

namespace SignedGiuga

open ConjectureLab.LehmerTotient.Graph

/-- Anchor R is any cofactor from the same residue class. -/
theorem square_lift {D R q m e z : ℤ} (hs : e ^ 2 = 1)
    (hr : D ∣ R - q*m) (hz : q*z = D*m - e) :
    D^2 ∣ (e*D*R + q)*z + e := by
  obtain ⟨w,hw⟩ := hr
  refine ⟨e*(m^2 + w*z), ?_⟩
  linear_combination (e*D*z)*hw + (1+e*D*m)*hz - (D*m)*hs

/-- An exact uniform height bound, including the plus sign. -/
theorem short_ordinate {D m q : ℕ} {e z : ℤ}
    (hs : e = 1 ∨ e = -1) (hd : 1 < D*m) (hq : 0 < q)
    (hz : (q:ℤ)*z = (D:ℤ)*m - e) :
    0 < z ∧ z.natAbs*q^2 < 2*(D*q*m) := by
  have h1 : (1:ℤ) < (D:ℤ)*m := by exact_mod_cast hd
  have h2 : (0:ℤ) < q := by exact_mod_cast hq
  have pz : 0 < z := by
    apply pos_of_mul_pos_right (a := (q:ℤ)) _ h2.le
    rw [hz]
    rcases hs with h | h <;> omega
  have h3 : (q:ℤ)*z < 2*(D:ℤ)*m := by
    rw [hz]
    rcases hs with h | h <;> linarith
  have hx : z.natAbs*q < 2*D*m := by
    have ht : (z.natAbs:ℤ)*(q:ℤ) < 2*(D:ℤ)*m := by
      rw [Int.natCast_natAbs, abs_of_pos pz, mul_comm]
      exact h3
    exact_mod_cast ht
  exact ⟨pz, (by
    calc
      z.natAbs*q^2 = z.natAbs*q*q := by ring
      _ < 2*D*m*q := Nat.mul_lt_mul_of_pos_right hx hq
      _ = 2*(D*q*m) := by ring)⟩

/-- The factor D is fixed. The anchor and all other data may vary with
the family. The index covers the columns 1,...,h^(r-1),z,...,zh^r. -/
theorem lift_determinant {D X H Z r : ℕ} {e R : ℤ}
    {q m : Index r → ℕ} {z : Index r → ℤ}
    (hs : e = 1 ∨ e = -1)
    (hr : ∀ i, (D:ℤ) ∣ R - (q i:ℤ)*m i)
    (hz : ∀ i, (q i:ℤ)*z i = (D:ℤ)*m i - e)
    (hd : ∀ i, 1 < D*m i) (hq : ∀ i, 0 < q i)
    (hh : 1 ≤ H) (hi : ∀ i, X ≤ q i ∧ q i ≤ X + H)
    (hw : ∀ i, 2*(D*q i*m i) ≤ (Z+1)*q i^2)
    (hsize : (2*r+1).factorial * ((H^r)^r * (Z*H^r)^(r+1)) < (D^2)^r) :
    (graphMatrix (fun i => (q i:ℤ) - X) z).det = 0 := by
  have he : e^2 = 1 := by rcases hs with h|h <;> rw [h] <;> norm_num
  apply graph_vanishes (a := e*D*R+X) (f := -e) (N := (D:ℤ)^2)
    (H := H) (Z := Z) _ hh
  · intro i
    obtain ⟨hl,hu⟩ := hi i
    omega
  · intro i
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right
      ((short_ordinate hs (hd i) (hq i) (hz i)).2.trans_le (hw i)))
  · simpa only [Int.natAbs_pow,Int.natAbs_natCast] using hsize
  · intro i
    rw [show e*D*R+X+((q i:ℤ)-X) = e*D*R+q i by ring,sub_neg_eq_add]
    exact square_lift he (hr i) (hz i)

#print axioms square_lift
#print axioms short_ordinate
#print axioms lift_determinant

end SignedGiuga
