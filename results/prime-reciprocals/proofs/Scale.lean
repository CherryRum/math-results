import Threshold

namespace NearInteger
/-- An explicit density bound on a large dyadic interval. -/
theorem large_window {a : ℚ} (ha : a ≤ 4) :
    3000000 * (census (2^160) a).card < 2^160 := by
  have h : 9*a*((↑(2^38:ℕ)):ℚ)^4 ≤ ↑(2^160:ℕ) := by
    push_cast
    linarith
  have upper := below_two (X := 2^160) (Y := 2^38) (by norm_num) (by norm_num) ha h
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 3000000 upper)
  set_option maxRecDepth 10000 in
    decide +kernel
#print axioms large_window
end NearInteger
