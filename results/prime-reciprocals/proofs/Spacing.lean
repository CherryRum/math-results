import Shift

namespace Weighted
open Giuga.Divisor Finset SignedGiuga

private theorem scaled_num (b D : ℕ) (hd : D ≠ 0) :
    ∃ r : ℕ, (b:ℤ)*numerator D*active b D =
      (D:ℤ)*((b:ℤ)*numerator (active b D) + (r:ℤ)*active b D) := by
  obtain ⟨r,he⟩ := remove_primes b D
  refine ⟨r, ?_⟩
  unfold S at he
  have u0 := (support_sq b D).ne_zero
  rw [← numerator_ratio hd,← numerator_ratio u0] at he
  have e : (b:ℚ)*numerator D*active b D =
      (D:ℚ)*((b:ℚ)*numerator (active b D) + (r:ℚ)*active b D) := by
    have d0 : (D:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have u1 : (active b D:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u0
    field_simp at he
    linarith
  exact_mod_cast e

/-- Two completions of D have congruent cofactors modulo the product
of distinct prime factors of D not dividing the multiplier b. -/
theorem cofactor {b D x y : ℕ} {h : ℤ}
    (hx : D*x ≠ 0) (hy : D*y ≠ 0) (g : Good b h (D*x)) (f : Good b h (D*y)) :
    x ≡ y [MOD active b D] := by
  have hd := (mul_ne_zero_iff.mp hx).1
  obtain ⟨r,hnum⟩ := scaled_num b D hd
  obtain ⟨k,hk⟩ := ((restrict_good hx g).trans (restrict_good hy f).symm).dvd
  have hc := (support_coprime b D).mul_right (numerator_coprime (support_sq b D))
  refine Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one (Nat.modEq_iff_dvd.mpr ?_)
  have hd' : (D:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  push_cast
  refine ⟨k-(r:ℤ)*(y-x),mul_left_cancel₀ hd' ?_⟩
  linear_combination (active b D:ℤ)*hk - ((y:ℤ)-x)*hnum

/-- This holds for every common divisor, including those with repeated
prime factors and with no restrictions on the sign or size of h. -/
theorem common_modulus {b D n m : ℕ} {h : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (gn : Good b h n) (gm : Good b h m) (dn : D ∣ n) (dm : D ∣ m) :
    n ≡ m [MOD D*active b D] := by
  obtain ⟨x,rfl⟩ := dn
  obtain ⟨y,rfl⟩ := dm
  exact (cofactor hn hm gn gm).mul_left' D

/-- Count members in the integer interval (X, X+Y]. For Y positive,
the exact progression bound is ceil(Y / (D * active b D)). -/
theorem count {b D X Y : ℕ} {h : ℤ} (hd : D ≠ 0) (hy : 0 < Y) (s : Finset ℕ)
    (hs : ∀ n ∈ s, Good b h n ∧ D ∣ n ∧ X < n ∧ n ≤ X+Y) :
    s.card ≤ (Y-1)/(D*active b D) + 1 := by
  let L := D*active b D
  have hl : 0 < L := Nat.pos_of_ne_zero (mul_ne_zero hd (support_sq b D).ne_zero)
  let code (n : ℕ) := (n-(X+1))/L
  have step : ∀ n ∈ s, ∀ m ∈ s, n < m → code n < code m := by
    intro n hn m hm hlt
    obtain ⟨gn,dn,h₁,_⟩ := hs n hn
    obtain ⟨gm,dm,_,_⟩ := hs m hm
    have hh : n ≡ m [MOD L] := common_modulus (by omega) (by omega) gn gm dn dm
    have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' hlt.le).mp hh)
    have hc : n-(X+1)+L ≤ m-(X+1) := by omega
    have hu := Nat.div_le_div_right (c:=L) hc
    rw [Nat.add_div_right _ hl] at hu
    exact hu
  rw [← card_range ((Y-1)/(D*active b D)+1)]
  refine card_le_card_of_injOn code ?_ ?_
  · intro n hn
    have := (hs n hn).2.2.2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n-(X+1) ≤ Y-1)))
  · intro n hn m hm eq
    exact (lt_trichotomy n m).elim (fun lt => ((step n hn m hm lt).ne eq).elim)
      (fun q => q.elim id fun gt => ((step m hm n hn gt).ne eq.symm).elim)

#print axioms common_modulus
#print axioms count
end Weighted
