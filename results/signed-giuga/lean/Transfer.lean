import Divisor
import Window
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SignedGiuga

open Giuga.Divisor ConjectureLab.LehmerTotient.Graph

/-- The input to the counting problem is exactly integrality of the
signed reciprocal sum, after multiplying it by n. -/
theorem test_iff {e : ℤ} {n : ℕ} (hs : e = 1 ∨ e = -1) (hn : n ≠ 0) :
    Test n e ↔ (n:ℤ) ∣ (numerator n:ℤ) - e := by
  refine ⟨numerator_dvd hs, ?_⟩
  intro h p hp hd
  have hm : (numerator n:ℤ) ≡ ((n / p : ℕ):ℤ) [ZMOD (p:ℤ)] :=
    Int.natCast_modEq_iff.mpr (numerator_mod hp hd hn)
  have hh : e ≡ (numerator n:ℤ) [ZMOD (p:ℤ)] :=
    Int.modEq_iff_dvd.mpr ((Int.natCast_dvd_natCast.mpr hd).trans h)
  exact (hh.trans hm).symm

def zCoord (e : ℤ) (D q m : ℕ) : ℤ := ((D:ℤ)*m - e)/q

theorem at_prime {e : ℤ} {D q m : ℕ} (hq : q.Prime) (ht : Test (D*q*m) e) :
    (q:ℤ) * zCoord e D q m = (D:ℤ)*m - e := by
  have eq : D*q*m = D*m*q := by ring
  rw [eq] at ht
  have h := (ht q hq (dvd_mul_left _ _)).symm.dvd
  rw [Nat.mul_div_cancel _ hq.pos, Nat.cast_mul] at h
  exact Int.mul_ediv_cancel_of_dvd h

theorem at_divisor {e : ℤ} {D q m R : ℕ} (hs : e = 1 ∨ e = -1)
    (ht : Test (D*q*m) e) (href : Test (D*R) e) :
    (D:ℤ) ∣ (R:ℤ) - (q:ℤ)*m := by
  have hd : 0 < D := Nat.pos_of_ne_zero fun h =>
    (Giuga.Divisor.squarefree hs ht).ne_zero (by simp [h])
  rw [mul_assoc] at ht
  have h := cofactor_unique hs ht href (dvd_mul_right D _) (dvd_mul_right D _)
  rw [Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd] at h
  simpa using (Int.natCast_modEq_iff.mpr h).dvd

/-- Uniform over all completions of a given D, even with different values
of the integral reciprocal sum. The same reference R works for every q. -/
theorem signed_window {e : ℤ} {D R : ℕ} (hs : e = 1 ∨ e = -1)
    (href : Test (D*R) e) (q m : ℕ) (hp : q.Prime)
    (ht : Test (D*q*m) e) (hd : 1 < D*m) :
    0 < zCoord e D q m ∧
    (D:ℤ)^2 ∣ (e*D*R+q)*zCoord e D q m+e ∧
    (zCoord e D q m).natAbs*q^2 < 2*(D*q*m) := by
  have he : e^2 = 1 := by rcases hs with h|h <;> rw [h] <;> norm_num
  have hz := at_prime hp ht
  obtain ⟨h1,h2⟩ := short_ordinate hs hd hp.pos hz
  exact ⟨h1,square_lift he (at_divisor hs ht href) hz,h2⟩

/-- A finite determinant conclusion directly from the prime cofactor test.
The first member supplies the reference R. No analytic hypothesis enters. -/
theorem signed_determinant {D X H Z r : ℕ} {e : ℤ}
    {q m : Index r → ℕ} (hs : e = 1 ∨ e = -1)
    (hp : ∀ i, (q i).Prime) (ht : ∀ i, Test (D*q i*m i) e)
    (hd : ∀ i, 1 < D*m i)
    (hh : 1 ≤ H) (hi : ∀ i, X ≤ q i ∧ q i ≤ X + H)
    (hw : ∀ i, 2*(D*q i*m i) ≤ (Z+1)*q i^2)
    (hsize : (2*r+1).factorial * ((H^r)^r * (Z*H^r)^(r+1)) < (D^2)^r) :
    (graphMatrix (fun i => (q i:ℤ) - X) (fun i => zCoord e D (q i) (m i))).det = 0 := by
  let j : Index r := Sum.inr 0
  have href : Test (D*(q j*m j)) e := by rw [← mul_assoc]; exact ht j
  exact lift_determinant (R := ((q j*m j:ℕ):ℤ)) hs (fun i => at_divisor hs (ht i) href)
    (fun i => at_prime (hp i) (ht i)) hd (fun i => (hp i).pos) hh hi hw hsize

#print axioms test_iff
#print axioms signed_window
#print axioms signed_determinant

end SignedGiuga
