
import Conjectures.Goldbach.LocalLegendreScaledMean
import Conjectures.Goldbach.LocalLegendreMovingBlocks

namespace LocalGoldbach.RowLCM
open Finset Filter
open scoped Topology

noncomputable def scaledWeight (n j : ℕ) := Real.log (mass (scaledPrimes n j))

theorem scaledWeight_nonneg (n j : ℕ) : 0 ≤ scaledWeight n j := by
  apply Real.log_nonneg
  exact_mod_cast (show 0 < mass (scaledPrimes n j) from
    prod_pos fun p hp => (mem_filter.mp hp).2.pos)

/-- A pointwise upper bound with a free sieve level; it holds simultaneously
at all scales, without any prime lower bound in the original row. -/
theorem scaled_sieve {n j : ℕ} (hn : 1 ≤ n) (hj : 0 < j) {Z : ℝ} (hz : 1 < Z) :
    scaledWeight n j ≤ (2 * ((2*(n:ℝ)+1)/j) / Real.log Z +
      6*Z*(1+Real.log Z)^3) * (2*Real.log ((n:ℝ)+1)) := by
  let x := (n:ℝ)^2 / j
  let y := (2*(n:ℝ)+1)/j
  have jp : (0:ℝ)<j := by exact_mod_cast hj
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have yc : x+y=((n:ℝ)+1)^2/j := by dsimp [x,y]; ring
  have inclusion : (scaledPrimes n j).card ≤ BrunTitchmarsh.primesBetween x (x+y) := by
    apply card_le_card
    intro p hp
    obtain ⟨prime,lo,hi⟩ := (mem_scaledPrimes hj).mp hp
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_,(Nat.le_floor_iff (by rw [yc]; positivity)).mpr ?_⟩,prime⟩
    · apply (div_le_iff₀ jp).mpr
      exact_mod_cast lo.le
    · rw [yc]; apply (le_div_iff₀ jp).mpr
      exact_mod_cast hi.le
  have upper := BrunTitchmarsh.primesBetween_le x y Z (by dsimp [x]; positivity)
      (by dsimp [y]; positivity) hz
  have ell : 0 ≤ 2*Real.log ((n:ℝ)+1) := by
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr inclusion).trans upper) ell)
  unfold scaledWeight mass
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (mem_filter.mp hp).2.ne_zero)]
  calc _ ≤ ∑ _p∈scaledPrimes n j,2*Real.log ((n:ℝ)+1) := by
             apply sum_le_sum
             intro p hp
             obtain ⟨prime,_,hi⟩ := (mem_scaledPrimes hj).mp hp
             have le := (Nat.le_mul_of_pos_right p hj).trans hi.le
             have h := Real.log_le_log (by exact_mod_cast prime.pos : 0 < (p:ℝ))
               (show (p:ℝ) ≤ ((n:ℝ)+1)^2 by exact_mod_cast le)
             simpa [Real.log_pow] using h
       _ = _ := by simp

/-- Explicit finite remainder in terms of the exponent of the sieve level. -/
theorem power_cap {n j : ℕ} (hn : 1 ≤ n) (hj : 0 < j) (hl : 1 ≤ Real.log ((n:ℝ)+1))
    {u : ℝ} (up : 0 < u) (u1 : u ≤ 1) :
    scaledWeight n j ≤ 8*((n:ℝ)+1)/(u*j) + 96*((n:ℝ)+1)^u*(Real.log ((n:ℝ)+1))^4 := by
  let w := (n:ℝ)+1
  have w1 : 1 < w := by dsimp [w]; exact_mod_cast (show 1 < n+1 by omega)
  have wp := zero_lt_one.trans w1
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  have h := scaled_sieve hn hj (Real.one_lt_rpow w1 up)
  change 1 ≤ Real.log w at hl
  rw [Real.log_rpow wp] at h
  change scaledWeight n j ≤ 8*w/(u*j) + 96*w^u*(Real.log w)^4
  have logpos : 0 < Real.log w := by linarith
  have hlin : 1+u*Real.log w ≤ 2*Real.log w := by nlinarith only [hl,mul_le_mul_of_nonneg_right u1 logpos.le]
  have hp := pow_le_pow_left₀ (show 0 ≤ 1+u*Real.log w by positivity) hlin 3
  have err := mul_le_mul_of_nonneg_left hp (show 0 ≤ 12*w^u*Real.log w by positivity)
  have main : 2*((2*(n:ℝ)+1)/j)/(u*Real.log w)*(2*Real.log w) ≤ 8*w/(u*j) := by
    field_simp [logpos.ne']; dsimp [w]; linarith
  change scaledWeight n j ≤ (_+6*w^u*(1+u*Real.log w)^3)*(2*Real.log w) at h
  linarith only [h,main,err]

/-- The threshold on n is independent of the scale j. -/
theorem uniform_scaled_cap {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 0 < j →
      scaledWeight n j ≤ (8+δ)*((n:ℝ)+1)/j + ε*((n:ℝ)+1) := by
  let u := 8/(8+δ)
  have pos : 0 < 8+δ := by linarith
  have up : 0 < u := by dsimp [u]; positivity
  have u1 : u < 1 := (div_lt_one pos).mpr (by linarith)
  have inf : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n:ℝ) ≤ (n:ℝ)+1)
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp inf).eventually_ge_atTop 1,
    inf.eventually (GoldbachOC103.eventually_power_log_bound u 1 96 ε 4 u1 he)] with n hn hl er
  intro j hj
  have b := power_cap hn hj hl up u1.le
  have rem := er.2
  rw [Real.rpow_one] at rem
  have jp : (j:ℝ)≠0 := by exact_mod_cast hj.ne'
  have eq : 8*((n:ℝ)+1)/(u*j)=(8+δ)*((n:ℝ)+1)/j := by
    dsimp [u]; field_simp
  rw [eq] at b
  linarith only [b,rem]

/-- The signed margin approaches the target log product on the linear
scale on each row whenever the scale grows and the identity applies. -/
theorem vanishing_loss {j : ℕ → ℕ} (grow : Tendsto j atTop atTop) :
    Tendsto (fun n : ℕ => scaledWeight n (j n)/((n:ℝ)+1)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have inf : Tendsto (fun n => (j n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  filter_upwards [uniform_scaled_cap (δ:=1) (by norm_num) (ε:=ε/3) (by positivity),
    inf.eventually_gt_atTop (27/ε),grow.eventually_ge_atTop 1] with n upper size jp
  have pos : (0:ℝ)<j n := by exact_mod_cast jp
  have frac : 9/(j n:ℝ) < ε/3 := (div_lt_iff₀ pos).mpr (by
    have le := (div_lt_iff₀ he).mp size
    linarith)
  have bound := upper (j n) jp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (scaledWeight_nonneg ..) (by positivity))]
  apply (div_lt_iff₀ (by positivity)).mpr
  have mul := mul_lt_mul_of_pos_right frac (show 0 < (n:ℝ)+1 by positivity)
  rw [show (8+1)*((n:ℝ)+1)/(j n:ℝ) = 9/(j n:ℝ)*((n:ℝ)+1) by ring] at bound
  nlinarith only [bound,mul,show 0 < ε*((n:ℝ)+1) by positivity]

private theorem log_row_eq_mass {n : ℕ} (hn : 2 ≤ n) :
    Real.log (mass ((row n).filter Nat.Prime)) = SquareRichIntervals.mass n := by
  have eq : (row n).filter Nat.Prime = SquareRichIntervals.primes n := by
    ext p
    rw [mem_filter,SquareRichIntervals.mem_primes]
    constructor
    · rintro ⟨hr,prime⟩; exact ⟨prime,mem_Ioo.mp (mem_filter.mp hr).1⟩
    · rintro ⟨prime,lo,hi⟩
      have above := (Nat.le_self_pow (by decide : 2≠0) n).trans_lt lo
      exact ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi⟩,Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))⟩,prime⟩
  unfold mass SquareRichIntervals.mass
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (mem_filter.mp hp).2.ne_zero),eq]

theorem margin_balance {n z : ℕ} (big : 3*firstPair z ≤ n) :
    margin n z = SquareRichIntervals.mass n - scaledWeight n (firstPair z) := by
  have := (pair_facts z).1
  rw [margin_eq big,log_row_eq_mass (by omega)]
  rfl

open Classical in
/-- A uniform guarantee for the actual certificate on a positive proportion
of the rows of every short block, simultaneously for every eligible cutoff. -/
theorem moving_margin_fraction (a : ℝ) (lo : 1/3 < a) (hi : a < 1) :
    ∀ᶠ N : ℕ in atTop, let m := ⌈(N:ℝ)^a⌉₊
      m ≤ 98*((range m).filter (fun k => ∀ z : ℕ, 143 ≤ firstPair z → 3*firstPair z ≤ N+k →
        (N:ℝ)/3 ≤ margin (N+k) z)).card := by
  classical
  obtain ⟨T,hT⟩ := eventually_atTop.mp (uniform_scaled_cap (δ:=1) (by norm_num) (ε:=1/128) (by norm_num))
  filter_upwards [LocalLegendre.MovingBlocks.power_block a lo hi,eventually_ge_atTop T,
    eventually_ge_atTop 2] with N block NT N2
  let m := ⌈(N:ℝ)^a⌉₊
  obtain ⟨_,short,many,_⟩ := block
  refine many.trans (Nat.mul_le_mul_left 98 (card_le_card ?_))
  intro k hk
  obtain ⟨km,rich⟩ := mem_filter.mp hk
  have kbound := mem_range.mp km
  change (N:ℝ)/2 ≤ SquareRichIntervals.mass (N+k) at rich
  apply mem_filter.mpr ⟨km,?_⟩
  intro z jmin big
  have jpos := (pair_facts z).1
  have h := hT (N+k) (by omega) (firstPair z) (by omega)
  have jreal : (143:ℝ) ≤ firstPair z := by exact_mod_cast jmin
  have NR : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have size : ((N+k:ℕ):ℝ)+1 ≤ 2*(N:ℝ) := by exact_mod_cast (show N+k+1≤2*N by omega)
  have f : (8+1)*(((N+k:ℕ):ℝ)+1)/(firstPair z:ℝ) ≤ 9*(2*N)/143 := by
    apply div_le_div₀ (by positivity) (by linarith) (by norm_num) jreal
  rw [margin_balance big]
  linarith only [rich,h,f,size,NR]

#print axioms uniform_scaled_cap
#print axioms vanishing_loss
#print axioms moving_margin_fraction
end LocalGoldbach.RowLCM
