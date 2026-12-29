import OMAReductions.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R2

-- Credit: @CherryRum

open Filter Real Asymptotics
open scoped Topology Classical

/-- An explicit sufficient condition for the second step. -/
theorem fourthLogSuffices (moment :
    (fun N : ℕ => ∑ i ∈ Finset.range N,
      ((Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i : ℕ) : ℝ) ^ 2) =O[atTop]
        fun N : ℕ => (N : ℝ) * (Real.log N)^4) : OMA.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R2.H2 := by
  intro δ hd
  have h : (fun x : ℝ => (log x)^4) =o[atTop] fun x : ℝ => x ^ δ := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (4:ℕ) hd
  have hn := h.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm := (isBigO_refl (fun N : ℕ => (N : ℝ)) atTop).mul_isLittleO hn
  simpa only [Nat.cast_sum, Nat.cast_pow, Function.comp_def] using moment.trans_isLittleO hm

#print axioms fourthLogSuffices
