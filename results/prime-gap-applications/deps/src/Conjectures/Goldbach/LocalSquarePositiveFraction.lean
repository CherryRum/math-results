import Conjectures.Goldbach.LocalSquareClosePairs
import Conjectures.Cuts.Task636e1b9182c92dbd48d71a41

namespace LocalGoldbach.SquareRichIntervals
open Finset Filter

/-- A quantitative replacement for the little-o bound on the sieve remainder. -/
private theorem log_fourth_bound {Z : ℝ} (hz : (2:ℝ)^64 ≤ Z) :
    1 ≤ Real.log Z ∧ (Real.log Z)^4 ≤ 1/288 * Z := by
  have ht := Real.log_le_log (by positivity) hz
  rw [Real.log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  have h32 : 32 ≤ Real.log Z := by linarith [Real.log_two_gt_d9]
  have h8 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) h32 8
  have hb : 288*479001600 ≤ (Real.log Z)^8 := by linarith
  have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ (Real.log Z)^4 by positivity)
  have he := Real.pow_div_factorial_le_exp (Real.log Z) (by linarith : 0 ≤ Real.log Z) 12
  rw [Real.exp_log (lt_of_lt_of_le (by positivity) hz)] at he
  norm_num [Nat.factorial] at he
  constructor
  · linarith
  · linarith only [show 288*479001600 * (Real.log Z)^4 ≤ (Real.log Z)^12 by
                      convert hh using 1; ring,he]

theorem uniform_cap_of_large {N : ℕ} (hlarge : 2^128 ≤ N) :
    ∀ n : ℕ, N ≤ n → n < 2*N → mass n ≤ 49*N := by
  intro n hn hn'
  let Z := Real.sqrt (N:ℝ)
  have hZ : Z^2 = (N:ℝ) := Real.sq_sqrt (by positivity)
  have hbig : (2:ℝ)^64 ≤ Z := Real.le_sqrt_of_sq_le
    (by rw [← pow_mul]; exact_mod_cast hlarge)
  obtain ⟨hℓ,harr⟩ := log_fourth_bound hbig
  have hz : 2 ≤ Z := le_trans (by norm_num) hbig
  have hnN : 0 < N := lt_of_lt_of_le (by norm_num) hlarge
  clear hbig hlarge
  have hL : logBound N ≤ 6 * Real.log Z := by
    unfold logBound
    push_cast
    rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity), ← hZ,Real.log_pow]
    have := Real.log_le_log (by norm_num : 0 < (2:ℝ)) hz
    norm_num only [Nat.cast_ofNat]
    linarith
  let x : ℝ := ((n^2:ℕ):ℝ)
  let y : ℝ := ((4*N:ℕ):ℝ)
  have hc : (primes n).card ≤ BrunTitchmarsh.primesBetween x (x+y) := by
    apply card_le_card
    intro p hp
    obtain ⟨hpp,hlo,hhi⟩ := mem_primes.mp hp
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨?_,?_⟩,hpp⟩
    · change ⌈((n^2:ℕ):ℝ)⌉₊ ≤ p
      rw [Nat.ceil_natCast]; exact hlo.le
    · change p ≤ ⌊((n^2:ℕ):ℝ) + ((4*N:ℕ):ℝ)⌋₊
      rw [← Nat.cast_add, Nat.floor_natCast]
      rw [show (n+1)^2=n^2+2*n+1 by ring] at hhi
      omega
  have hn₀ : 0 < n := by omega
  have hN₀ : 0 < N := by omega
  have hp := BrunTitchmarsh.primesBetween_le x y Z
    (by dsimp [x]; positivity) (by dsimp [y]; positivity) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans hp)
    (show 0 ≤ 6*Real.log Z by linarith)
  have hm := (mass_le_count hn').trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have hmain : 2*y/Real.log Z*(6*Real.log Z) = 48*N := by
    dsimp [y]; push_cast
    field_simp [show Real.log Z ≠ 0 by linarith]; ring
  have hpow : (1+Real.log Z)^3 ≤ (2*Real.log Z)^3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have herr := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 36*Z*Real.log Z by positivity)
  rw [add_mul,hmain] at hmul
  have hzpos : 0 ≤ Z := by linarith
  nlinarith [mul_le_mul_of_nonneg_left harr hzpos]

theorem eventual_uniform_cap :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, N ≤ n → n < 2*N → mass n ≤ 49*N := by
  filter_upwards [eventually_ge_atTop (2^128)] with N hN
  exact uniform_cap_of_large hN

/-- The fraction is uniform in the scale; the starting scale is not explicit. -/
theorem eventual_rich_fraction :
    ∀ᶠ N : ℕ in atTop, N ≤ 49*(rich N).card := by
  classical
  filter_upwards [eventual_mass_sum,eventual_uniform_cap,eventually_ge_atTop 2] with N hsum hcap hN
  have hbd : ∑ j ∈ range N, mass (N+j) ≤ (N:ℝ)^2 + (rich N).card * (49*N) := by
    calc
      _ ≤ ∑ j ∈ range N, ((N:ℝ) + if (N:ℝ) ≤ mass (N+j) then 49*(N:ℝ) else 0) := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        split_ifs with h
        · linarith [hcap (N+j) (by omega) (by omega),Nat.cast_nonneg (α := ℝ) N]
        · linarith
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [rich,pow_two]
  by_contra! h
  have hr : 49*((rich N).card:ℝ) < N := by exact_mod_cast h
  nlinarith [mul_lt_mul_of_pos_left hr (by exact_mod_cast (show 0 < N by omega) : (0:ℝ)<N)]

private theorem joint_fraction_of_count {N c : ℕ} (hN : 2 ≤ N) (hcnt : N ≤ c*(rich N).card) :
    ∀ r : ℕ, 0 < r →
    2048*r*(SquareClosePairs.densityDenom N)^2 ≤ N →
    let K := SquareClosePairs.densityDenom N
    N ≤ c*((range N).filter (fun j =>
      N ≤ (primes (N+j)).card*K ∧
      N ≤ 8*K*(SquareClosePairs.centers (N+j) r (2048*r*K^2)).card)).card := by
  intro r hr hfit
  apply hcnt.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro j hj
  obtain ⟨hp,_⟩ := mem_filter.mp hj
  have hj' := mem_range.mp hp
  have hd := SquareClosePairs.rich_prime_count hj
  let K := SquareClosePairs.densityDenom N
  change N ≤ (primes (N+j)).card*K at hd
  have hK : 0 < K := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hd; omega
  have hb := SquareClosePairs.many_centers (by omega : 2 ≤ N+j) (by omega : N+j < 2*N) hK hr hd hfit
  refine mem_filter.mpr ⟨hp,hd,?_⟩
  exact (hd.trans (Nat.mul_le_mul_right K hb)).trans_eq (by ring)

/-- A fixed fraction of the square intervals support many different short-pair
midpoints at every multiplicity allowed by the finite counting estimate. -/
theorem eventual_joint_fraction : ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 0 < r →
    2048*r*(SquareClosePairs.densityDenom N)^2 ≤ N →
    let K := SquareClosePairs.densityDenom N
    N ≤ 49*((range N).filter (fun j =>
      N ≤ (primes (N+j)).card*K ∧
      N ≤ 8*K*(SquareClosePairs.centers (N+j) r (2048*r*K^2)).card)).card := by
  filter_upwards [eventual_rich_fraction,eventually_ge_atTop 2] with N hcnt hN
  exact joint_fraction_of_count hN hcnt

/-- Explicit room for a logarithmically growing multiplicity in a single bin. -/
theorem width_of_large {N : ℕ} (hlarge : 2^128 ≤ N) :
    let K := SquareClosePairs.densityDenom N
    0 < K ∧ 2048*K*K^2 ≤ N := by
  let K := SquareClosePairs.densityDenom N
  have hn : 2 ≤ N := le_trans (by norm_num) hlarge
  have h128 : (2:ℝ)^128 ≤ N := by exact_mod_cast hlarge
  have ht := Real.log_le_log (by positivity) h128
  rw [Real.log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  have h64 : 64 ≤ Real.log (N:ℝ) := by linarith [Real.log_two_gt_d9]
  have ht9 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) h64 9
  have h9 : 256000*479001600 ≤ (Real.log (N:ℝ))^9 := by linarith
  have hm := mul_le_mul_of_nonneg_right h9
    (show 0 ≤ (Real.log (N:ℝ))^3 by positivity)
  have he := Real.pow_div_factorial_le_exp (Real.log (N:ℝ)) (by linarith : 0 ≤ Real.log (N:ℝ)) 12
  rw [Real.exp_log (by positivity)] at he
  norm_num [Nat.factorial] at he
  have hb : 256000*(Real.log (N:ℝ))^3 ≤ N := by
    linarith only [show 256000*479001600 * (Real.log (N:ℝ))^3 ≤ (Real.log (N:ℝ))^12 by
                     convert hm using 1; ring,he]
  have hL : logBound N = 2*(Real.log 2+Real.log N) := by
    unfold logBound
    push_cast
    rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)]
    norm_num
  have hp : 0 < logBound N := by rw [hL]; linarith [Real.log_two_gt_d9]
  have hc := Nat.ceil_lt_add_one hp.le
  change (K:ℝ) < _ at hc
  rw [hL] at hc
  have hk : (K:ℝ) ≤ 5*Real.log N := by linarith [Real.log_two_lt_d9]
  have h3 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ K) hk 3
  exact ⟨Nat.ceil_pos.mpr hp,by
    exact_mod_cast (show 2048*(K:ℝ)*(K:ℝ)^2 ≤ N by nlinarith only [h3,hb])⟩

private theorem explicit_mass {N : ℕ} (hlarge : 2^128 ≤ N) :
    (5/4:ℝ)*(N:ℝ)^2 ≤ ∑ j ∈ range N, mass (N+j) := by
  rw [band_mass_identity]
  have hn : 2 ≤ N := le_trans (by norm_num) hlarge
  have hnr : (2:ℝ) ≤ N := by exact_mod_cast hn
  have h7 : 7 ≤ (2*N)^2 := by nlinarith
  have hpsi := Chebyshev.psi_ge_of_seven_le h7
  push_cast at hpsi
  have hrem := Chebyshev.psi_sub_theta_le (x:=(2*(N:ℝ))^2) (by nlinarith)
  rw [Real.sqrt_sq (by positivity)] at hrem
  have hup := Chebyshev.theta_le_log4_mul_x (x:=(N:ℝ)^2) (by positivity)
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at hup
  norm_num only [Nat.cast_ofNat] at hup
  let K := SquareClosePairs.densityDenom N
  obtain ⟨hK,hfit⟩ := width_of_large hlarge
  change 0 < K at hK
  change 2048*K*K^2 ≤ N at hfit
  have hsmall : 100*K ≤ N := (show 100*K ≤ 2048*K*K^2 by
    calc 100*K ≤ 2048*K := Nat.mul_le_mul_right K (by norm_num)
         _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)).trans hfit
  have hceil : Real.log ((2*(N:ℝ))^2) ≤ (K:ℝ) := by
    have h := Nat.le_ceil (logBound N)
    simpa [K,SquareClosePairs.densityDenom,logBound] using h
  have h100 : 100*(K:ℝ) ≤ N := by exact_mod_cast hsmall
  have herr := mul_le_mul_of_nonneg_left
    (show 100*Real.log ((2*(N:ℝ))^2) ≤ N by linarith) (show 0 ≤ (N:ℝ) by positivity)
  have hlo := mul_le_mul_of_nonneg_right (show (2/3:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (show 0 ≤ (N:ℝ)^2 by positivity)
  nlinarith

/-- From an explicit starting scale, a positive proportion of all square intervals carry
many distinct even targets, and their total across the band has an explicit lower bound. -/
theorem explicit_joint {N : ℕ} (hlarge : 2^128 ≤ N) :
    let K := SquareClosePairs.densityDenom N
    0 < K ∧ 2048*K*K^2 ≤ N ∧
    ∀ r : ℕ, 0 < r → 2048*r*K^2 ≤ N →
      N ≤ 196*((range N).filter (fun j =>
        N ≤ (primes (N+j)).card*K ∧
        N ≤ 8*K*(SquareClosePairs.centers (N+j) r (2048*r*K^2)).card)).card ∧
      N^2 ≤ 32*K*(SquareClosePairs.bandCenters N r (2048*r*K^2)).card := by
  have hn : 2 ≤ N := le_trans (by norm_num) hlarge
  obtain ⟨hK,hfit⟩ := width_of_large hlarge
  refine ⟨hK,hfit,?_⟩
  have hm := explicit_mass hlarge
  have ht := SquareClosePairs.band_mass_le N
  have hs : (N:ℝ)^2 ≤ 4*∑ j ∈ rich N, mass (N+j) := by linarith
  have hu : (∑ j ∈ rich N, mass (N+j)) ≤ (rich N).card * (49*N:ℝ) := by
    calc _ ≤ ∑ _j ∈ rich N, (49*N:ℝ) := by
              apply sum_le_sum
              intro j hj
              have := mem_range.mp (mem_filter.mp hj).1
              exact uniform_cap_of_large hlarge _ (by omega) (by omega)
         _ = _ := by simp
  have hcnt : N ≤ 196*(rich N).card := by
    by_contra! h
    have hr : 196*((rich N).card:ℝ) < N := by exact_mod_cast h
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    nlinarith [mul_lt_mul_of_pos_left hr hp]
  intro r hr hwidth
  refine ⟨joint_fraction_of_count hn hcnt r hr hwidth,?_⟩
  let K := SquareClosePairs.densityDenom N
  let B := (SquareClosePairs.bandCenters N r (2048*r*K^2)).card
  have hc := SquareClosePairs.rich_mass_le_centers hn hr hwidth
  change _ ≤ (B:ℝ) * (8*(K:ℝ)) at hc
  change N^2 ≤ 32*K*B
  exact_mod_cast (show (N:ℝ)^2 ≤ 32*(K:ℝ)*(B:ℝ) by nlinarith)

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 300 in
/-- At the first permitted scale the bounds can be read using only integers. -/
theorem example_scale :
    let N : ℕ := 2^128
    let H : ℕ := 2048*179^3
    10^36 ≤ ((range N).filter (fun j =>
      10^35 ≤ (SquareClosePairs.centers (N+j) 179 H).card)).card ∧
    10^73 ≤ (SquareClosePairs.bandCenters N 179 H).card := by
  let N : ℕ := 2^128
  have hL : logBound N = 258*Real.log 2 := by
    have he : (2*N)^2 = 2^258 := by decide +kernel
    unfold logBound
    rw [he, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num
  have hk : SquareClosePairs.densityDenom N = 179 := by
    unfold SquareClosePairs.densityDenom
    apply (Nat.ceil_eq_iff (by decide : (179:ℕ) ≠ 0)).mpr
    rw [hL]
    constructor <;> norm_num <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
  obtain ⟨hk₀,hfit,hjoint⟩ := explicit_joint (N:=N) (le_refl _)
  rw [hk] at hk₀ hfit hjoint
  obtain ⟨ha,hb⟩ := hjoint 179 hk₀ hfit
  have lower {a : ℕ} (h : N ≤ 196*a) : 10^36 ≤ a := by
    change 2^128 ≤ 196*a at h
    omega
  have middle {a : ℕ} (h : N ≤ 8*179*a) : 10^35 ≤ a := by
    change 2^128 ≤ 8*179*a at h
    omega
  have upper {a : ℕ} (h : N^2 ≤ 32*179*a) : 10^73 ≤ a := by
    change (2^128)^2 ≤ 32*179*a at h
    omega
  refine ⟨(lower ha).trans (card_le_card ?_),upper hb⟩
  intro j hj
  obtain ⟨hj',_,hm⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj',middle hm⟩

#print axioms example_scale
#print axioms explicit_joint
#print axioms eventual_rich_fraction
#print axioms eventual_joint_fraction
end LocalGoldbach.SquareRichIntervals
