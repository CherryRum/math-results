import Threshold

/-! An explicit fourth-power bound for composite integers at or below the
critical threshold. All square roots and logarithms in the proof are discrete. -/
namespace NearInteger

private theorem fourth_root {X : ℕ} (hx : 64 ≤ X) :
    ∃ Y : ℕ, 0 < Y ∧ 36 * Y^4 ≤ X ∧ X ≤ 576 * Y^4 := by
  let R := X / 36
  let Y := R.sqrt.sqrt
  have hy : 0 < Y := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by unfold R; omega))
  have hl : Y^4 ≤ R := by
    rw [show (4:ℕ) = 2 * 2 by decide, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.le_sqrt'.mp (le_refl Y)) 2).trans
      (Nat.le_sqrt'.mp (le_refl R.sqrt))
  have hu : R < (Y+1)^4 := by
    rw [show (4:ℕ) = 2 * 2 by decide, pow_mul]
    exact (Nat.lt_succ_sqrt' R).trans_le
      (Nat.pow_le_pow_left (show R.sqrt+1 ≤ (Y+1)^2 from Nat.lt_succ_sqrt' R.sqrt) 2)
  refine ⟨Y,hy,?_,?_⟩
  · unfold R at hl
    omega
  · calc
      X ≤ 36 * (R+1) := (Nat.lt_mul_div_succ X (by decide : 0 < 36)).le
      _ ≤ 36 * (2*Y)^4 := Nat.mul_le_mul_left 36
        ((show R+1 ≤ (Y+1)^4 from hu).trans (Nat.pow_le_pow_left (by omega) 4))
      _ = 576 * Y^4 := by ring

private theorem error_scale (X Y : ℕ) :
    errorBound (2*X) Y * Y ≤ 8*X*(Nat.log 2 (2*X)+1)^2 := by
  let L := Nat.log 2 (2*X) + 1
  let U := budget (2*X) Y
  have hj : 2*L ≤ 2^L := by
    dsimp [L]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  have hv : U < 2^(2*L) := by
    calc
      U ≤ (2*L)*(2*X) := by
        dsimp [U, budget, L]
        rw [mul_add 2 (Nat.log 2 (2*X)) 1, mul_one]
        exact Nat.div_le_self _ _
      _ ≤ 2^L*(2*X) := Nat.mul_le_mul_right _ hj
      _ < 2^L*2^L := Nat.mul_lt_mul_of_pos_left
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*X)) (by positivity)
      _ = 2^(2*L) := by rw [two_mul L, pow_add 2 L L]
  have ht : Nat.log 2 U + 1 ≤ 2*L := by
    by_cases hu : U = 0
    · rw [hu,Nat.log_zero_right]
      dsimp [L]
      omega
    exact Nat.log_lt_of_lt_pow hu hv
  have hy : U * Y ≤ 4*X*L := by
    dsimp [U,budget,L]
    refine (Nat.div_mul_le_self _ _).trans (le_of_eq ?_)
    ring
  calc
    errorBound (2*X) Y * Y = (U*Y)*(Nat.log 2 U+1) := mul_right_comm _ _ _
    _ ≤ (4*X*L)*(2*L) := Nat.mul_le_mul hy ht
    _ = 8*X*(Nat.log 2 (2*X)+1)^2 := by dsimp [L]; ring

/-- Uniform fourth-power bound, with a equal to the square of the threshold. -/
theorem fourth_power {X : ℕ} {a : ℚ} (hx : 64 ≤ X) (ha : a ≤ 4) :
    (census X a).card ^ 4 ≤ 5760000 * X^3 * (Nat.log 2 (2*X)+1)^8 := by
  obtain ⟨Y,hy,hlo,hhi⟩ := fourth_root hx
  have ht : 9*a*(Y:ℚ)^4 ≤ X := by
    calc
      _ ≤ 9*4*(Y:ℚ)^4 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha (by norm_num)) (by positivity)
      _ = 36*(Y:ℚ)^4 := by ring
      _ ≤ (X:ℚ) := by exact_mod_cast hlo
  have ys : Y ≤ (2*X).sqrt := by
    apply Nat.le_sqrt'.mpr
    have h := Nat.pow_le_pow_right hy (by decide : 2 ≤ 4)
    omega
  let L := Nat.log 2 (2*X) + 1
  have h1 : 1 ≤ L^2 := Nat.one_le_pow 2 _ (by dsimp [L]; omega)
  have hs : (2*X).sqrt * Y ≤ 2*X*L^2 := by
    exact ((Nat.mul_le_mul_left _ ys).trans (Nat.sqrt_le (2*X))).trans
      (Nat.le_mul_of_pos_right _ h1)
  have hb : (census X a).card * Y ≤ 10*X*L^2 := by
    calc
      _ ≤ ((2*X).sqrt + errorBound (2*X) Y) * Y :=
        Nat.mul_le_mul_right _ (below_two hx hy ha ht)
      _ ≤ 2*X*L^2 + 8*X*L^2 := by rw [add_mul]; exact Nat.add_le_add hs (error_scale X Y)
      _ = 10*X*L^2 := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < X by omega)
  calc
    _ ≤ (census X a).card^4 * (576*Y^4) := Nat.mul_le_mul_left _ hhi
    _ = 576 * ((census X a).card*Y)^4 := by ring
    _ ≤ 576 * (10*X*L^2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 4)
    _ = _ := by dsimp [L]; ring

#print axioms fourth_power
end NearInteger
