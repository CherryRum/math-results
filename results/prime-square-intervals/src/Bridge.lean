import PrimeWidth
import Hilliard

/-!
# Discharging the analytic hypothesis of the portable file

The Chebyshev argument uses a longer block than the density proof. This
specialization at K = N² gives the required power saving directly.
-/
open Filter
namespace PrimeWidth

theorem sparse_from_longer : Sparse := by
  filter_upwards [LocalLegendre.RunAllStarts.longer, eventually_ge_atTop (1:ℕ)] with N v n
  have lower : (N:ℝ)^(39973/200000+27/200000:ℝ) ≤ ↑(N^2:ℕ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ N by exact_mod_cast n)
      (show (39973/200000+27/200000:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    exact h.trans (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) N)
  have b := v (N^2) _ (by norm_num) le_rfl lower
  rw [Nat.cast_pow] at b
  exact b

/-- The bound is now proved. Only the type of the original target is used. -/
theorem via_chebyshev : type_of% @OMA.S_oeis_a111252.main :=
  infinite_of_sparse sparse_from_longer

#print axioms sparse_from_longer
#print axioms via_chebyshev
end PrimeWidth
