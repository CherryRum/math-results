import Conjectures.Goldbach.LocalLegendreSmoothedWindow
import Conjectures.Goldbach.LocalSquarePositiveFraction

namespace LocalLegendre.MovingBlocks
open Finset Filter Chebyshev LocalGoldbach.SquareRichIntervals LocalLegendre.SmoothedWindow
noncomputable section

/-- Scale in square indices, before the absolute constant and integer rounding. -/
def indexScale (v n : ℝ) := n^(1-2*v)*(Real.log n)^7*Real.sqrt (Real.log n)

private theorem square_scale {v n : ℝ} (hn : 1 < n) :
    scale v (n^2) = (128*Real.sqrt 2)*n*indexScale v n := by
  have hpos : 0 < n := by linarith
  have he : (n^2)^(1-v)=n*n^(1-2*v) := by
    rw [mul_comm n, ← Real.rpow_add_one hpos.ne', ← Real.rpow_natCast_mul hpos.le]
    congr 1
    push_cast
    ring
  unfold scale width indexScale
  rw [he,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

def richIndices (n m : ℕ) : Finset ℕ := by
  classical exact (range m).filter (fun j => (n:ℝ)/2 ≤ mass (n+j))

private theorem telescope (n m : ℕ) :
    ∑ j ∈ range m, mass (n+j) = theta (((n+m:ℕ):ℝ)^2)-theta ((n:ℝ)^2) := by
  let f (j : ℕ) := theta (((n+j:ℕ):ℝ)^2)
  have he (j : ℕ) : mass (n+j) = f (j+1)-f j := by
    simp only [f, ← Nat.cast_pow, ← Nat.add_assoc]
    rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,mass,primes,eq_sub_iff_add_eq,
      sum_sdiff (Nat.primesLE_mono (Nat.pow_le_pow_left (by omega : n+j ≤ n+j+1) 2))]
  simp_rw [he]
  rw [sum_range_sub]
  simp [f]

/-- A deterministic finite transfer from actual prime mass to many rich
individual intervals, even if the start of the block is prescribed. -/
theorem fraction_of_mass {n m : ℕ} (hn : 2^128 ≤ n) (hm : m ≤ n)
    (hall : (n:ℝ)*m ≤ theta (((n+m:ℕ):ℝ)^2)-theta ((n:ℝ)^2)) :
    m ≤ 98*(richIndices n m).card := by
  classical
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← telescope] at hall
  have hsum : ∑ j ∈ range m, mass (n+j) ≤
      (m:ℝ)*((n:ℝ)/2)+(richIndices n m).card*(49*(n:ℝ)) := by
    calc _ ≤ ∑ j ∈ range m, ((n:ℝ)/2 + if (n:ℝ)/2 ≤ mass (n+j) then 49*(n:ℝ) else 0) := by
               apply sum_le_sum
               intro j hj
               have hj' := mem_range.mp hj
               split_ifs with h
               · linarith [uniform_cap_of_large hn (n+j) (by omega) (by omega)]
               · linarith
         _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [richIndices]
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_left (a:=(n:ℝ)) _ hpos
  nlinarith only [hall,hsum]

theorem count_at_rich {n m j : ℕ} (hm : m ≤ n) (hj : j ∈ richIndices n m) :
    (n:ℝ) ≤ 2*(primes (n+j)).card*logBound n := by
  classical
  obtain ⟨hr,h⟩ := mem_filter.mp hj
  have hj' := mem_range.mp hr
  have hh := mass_le_count (n:=n+j) (N:=n) (by omega)
  change (n:ℝ)/2 ≤ mass (n+j) at h
  linarith

/-- Every sufficiently large prescribed starting square admits rich intervals
in every block of the indicated length, down to a constant times indexScale. -/
theorem moving_fraction (v : ℝ) (hv₀ : 0 < v) (hv : v < 1/3) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    C*indexScale v n ≤ m → 4*m ≤ n → m ≤ 98*(richIndices n m).card := by
  obtain ⟨K,hK,X,hX⟩ := (show ∃ K : ℝ, 0 < K ∧ ∃ X : ℕ, ∀ x ≥ X, ∀ h : ℕ,
      K*scale v x ≤ h → h ≤ x → (h:ℝ)/2 ≤ theta ((x:ℝ)+h)-theta x from by
    obtain ⟨K,hK,h⟩ := prime_window v hv₀ hv
    exact ⟨K,hK,eventually_atTop.mp h⟩)
  refine ⟨K*(128*Real.sqrt 2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max X (2^128))] with n hn
  intro m hl hm
  have hnX := (le_max_left X _).trans hn
  have hn₀ := (le_max_right X _).trans hn
  have hn₁ : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  let h := 2*n*m+m^2
  have hh : h ≤ n^2 := by
    dsimp [h]
    nlinarith [Nat.mul_le_mul_right n hm,Nat.mul_le_mul hm (show m ≤ n by omega)]
  have hh' : K*scale v ((n^2:ℕ):ℝ) ≤ h := by
    rw [Nat.cast_pow,square_scale hn₁]
    have hb := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n (α:=ℝ))
    dsimp [h]
    push_cast
    nlinarith only [hb, mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (Nat.cast_nonneg m (α:=ℝ)),sq_nonneg (m:ℝ)]
  have hmass := hX (n^2) (hnX.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)) h hh' hh
  have heq : n^2+h = (n+m)^2 := by dsimp [h]; ring
  rw [← Nat.cast_add,heq,Nat.cast_pow,Nat.cast_pow] at hmass
  apply fraction_of_mass hn₀ (by omega)
  dsimp [h] at hmass
  push_cast at hmass ⊢
  nlinarith only [hmass,sq_nonneg (m:ℝ)]

/-- The block starts at the given square. For every fixed exponent strictly
between one third and one, no undetermined multiplicative constant is needed. -/
theorem power_block (a : ℝ) (ha : 1/3 < a) (ha₁ : a < 1) :
    ∀ᶠ n : ℕ in atTop, let m := ⌈(n:ℝ)^a⌉₊
      0 < m ∧ 4*m ≤ n ∧ m ≤ 98*(richIndices n m).card ∧
      ∀ j ∈ richIndices n m, (n:ℝ) ≤ 2*(primes (n+j)).card*logBound n := by
  let v := (1-a)/4+1/6
  have hv₀ : 0 < v := by dsimp [v]; linarith
  have hv : v < 1/3 := by dsimp [v]; linarith
  have hgap : 1-2*v < a := by dsimp [v]; linarith
  obtain ⟨C,hC,hmain⟩ := moving_fraction v hv₀ hv
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hmain, ht.eventually (GoldbachOC103.eventually_power_log_bound (1-2*v) a C 1 8
    hgap (by norm_num)), ht.eventually (GoldbachOC103.eventually_power_log_bound a 1 8 1 0
    ha₁ (by norm_num)), (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    eventually_ge_atTop 8] with n hblock hlo hhi hlog hn
  have hp := hlo.1
  have hnpos : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hp _
  change 1 ≤ Real.log (n:ℝ) at hlog
  have hs : Real.sqrt (Real.log (n:ℝ)) ≤ Real.log n := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Real.log (n:ℝ)),Real.one_le_sqrt.mpr hlog,
      sq_nonneg (Real.sqrt (Real.log (n:ℝ))-1)]
  have hlow : C*indexScale v n ≤ (n:ℝ)^a := by
    have hmul := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ C*(n:ℝ)^(1-2*v)*(Real.log n)^7 by positivity)
    have hsmall := hlo.2
    unfold indexScale
    nlinarith only [hmul,hsmall]
  have htop : 4*⌈(n:ℝ)^a⌉₊ ≤ n := by
    have hh := Nat.ceil_lt_add_one hnpos.le
    have hb := hhi.2
    simp only [Real.rpow_one,pow_zero,mul_one,one_mul] at hb
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    have h8 : (8:ℝ) ≤ n := by exact_mod_cast hn
    exact (mul_lt_mul_of_pos_left hh (by norm_num : (0:ℝ) < 4)).le.trans
      (by linarith only [hb,h8])
  exact ⟨Nat.ceil_pos.mpr hnpos,htop,hblock _ (hlow.trans (Nat.le_ceil _)) htop,
    fun _ hj => count_at_rich (by omega) hj⟩

#print axioms power_block
end
end LocalLegendre.MovingBlocks
