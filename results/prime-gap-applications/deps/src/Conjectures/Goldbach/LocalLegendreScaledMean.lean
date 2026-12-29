module

public import Conjectures.Goldbach.LocalLegendreScaledWindow
public import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section
namespace LocalGoldbach.RowLCM
open Finset Filter Chebyshev
open scoped Topology

private theorem no_pair_square (n z q : ℕ) (prime : q.Prime) : q*firstPair z ≠ n^2 := by
  let a := nextOddPrime z
  let b := nextOddPrime a
  have pa : a.Prime := (Nat.find_spec (Nat.exists_infinite_primes (max (z+1) 3))).2
  obtain ⟨bound,pb⟩ := Nat.find_spec (Nat.exists_infinite_primes (max (a+1) 3))
  change b.Prime at pb
  have ab : a < b := (le_max_left ..).trans bound
  intro eq
  have get {x y : ℕ} (px : x.Prime) (py : y.Prime) (ne : x ≠ y)
      (sq : q*(x*y) = n^2) : x=q := by
    have d : x∣n^2 := sq ▸ dvd_mul_of_dvd_right (dvd_mul_right x y) q
    obtain ⟨k,hk⟩ := px.dvd_of_dvd_pow d
    have e : x*(q*y)=x*(x*k^2) := by rw [hk] at sq; nlinarith only [sq]
    have div : x∣q*y := ⟨_,Nat.eq_of_mul_eq_mul_left px.pos e⟩
    exact (Nat.prime_dvd_prime_iff_eq px prime).mp ((px.dvd_mul.mp div).resolve_right
      (fun h => ne ((Nat.prime_dvd_prime_iff_eq px py).mp h)))
  have ea := get pa pb ab.ne eq
  have eb := get pb pa ab.ne.symm (by rw [mul_comm b a]; exact eq)
  exact ab.ne (ea.trans eb.symm)

private theorem log_scaled {n j : ℕ} (jp : 0 < j)
    (noSquare : ∀ q : ℕ, q.Prime → q*j ≠ (n+1)^2) :
    Real.log (mass (scaledPrimes n j)) =
      theta (((n+1)^2:ℕ)/ (j:ℝ)) - theta ((n^2:ℕ)/(j:ℝ)) := by
  let l := n^2/j
  let u := (n+1)^2/j
  have sets : scaledPrimes n j = u.primesLE \ l.primesLE := by
    ext q
    rw [mem_scaledPrimes jp,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
    constructor
    · rintro ⟨pp,lo,hi⟩
      exact ⟨⟨(Nat.le_div_iff_mul_le jp).mpr hi.le,pp⟩,
        fun h => (not_le_of_gt ((Nat.div_lt_iff_lt_mul jp).mpr lo)) h.1⟩
    · rintro ⟨⟨high,pp⟩,neg⟩
      have low : l < q := by by_contra! h; exact neg ⟨h,pp⟩
      exact ⟨pp,(Nat.div_lt_iff_lt_mul jp).mp low,
        ((Nat.le_div_iff_mul_le jp).mp high).lt_of_ne (noSquare q pp)⟩
  unfold mass
  rw [Nat.cast_prod]
  rw [Real.log_prod (fun q hq => by exact_mod_cast (mem_filter.mp hq).2.ne_zero),sets,
    theta_eq_sum_primesLE,theta_eq_sum_primesLE]
  simp only [Nat.floor_div_eq_div]
  apply eq_sub_of_add_eq
  exact sum_sdiff (Nat.primesLE_mono (Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.le_succ n) 2)))

/-- The signed logarithmic margin of the test at the lower cutoff. -/
noncomputable def margin (n z : ℕ) :=
  Real.log (mass (row n)) + Real.log (correction n (n^2/firstPair z) (initialLabels n z)) -
    Real.log (estimate n (initialLabels n z))

theorem margin_eq {n z : ℕ} (big : 3*firstPair z ≤ n) :
    margin n z = Real.log (mass ((row n).filter Nat.Prime)) -
      Real.log (mass (scaledPrimes n (firstPair z))) := by
  let D := initialLabels n z
  let t := n^2/firstPair z
  let Q := scaledPrimes n (firstPair z)
  have a : 0 < mass (row n) := prod_pos fun m hm =>
    (Nat.zero_le _).trans_lt (mem_Ioo.mp (mem_filter.mp hm).1).1
  have c : 0 < correction n t D := prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  have p : 0 < mass ((row n).filter Nat.Prime) := prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have q : 0 < mass Q := prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have eq := two_interval_identity big
  change mass (row n) * correction n t D * mass Q = estimate n D * _ at eq
  have h : 0 < estimate n D := by
    have pos := Nat.mul_pos (Nat.mul_pos a c) q
    rw [eq] at pos
    exact Nat.pos_of_mul_pos_right pos
  have logeq := congrArg (fun x : ℕ => Real.log x) eq
  push_cast at logeq
  rw [Real.log_mul (by exact_mod_cast (Nat.mul_pos a c).ne') (by exact_mod_cast q.ne'),
    Real.log_mul (by exact_mod_cast a.ne') (by exact_mod_cast c.ne'),
    Real.log_mul (by exact_mod_cast h.ne') (by exact_mod_cast p.ne')] at logeq
  change Real.log (mass (row n)) + Real.log (correction n t D) - Real.log (estimate n D) = _ - Real.log (mass Q)
  linarith only [logeq]

noncomputable def endpoint (j n : ℕ) :=
  theta ((n:ℝ)^2) - theta ((n:ℝ)^2/j)

private theorem margin_difference {n z : ℕ} (big : 3*firstPair z ≤ n) :
    margin n z = endpoint (firstPair z) (n+1) - endpoint (firstPair z) n := by
  have j2 := (pair_facts z).1
  have n2 : 2 ≤ n := by omega
  have rows : (row n).filter Nat.Prime = scaledPrimes n 1 := by
    ext p
    rw [mem_scaledPrimes (by decide),mul_one,mem_filter]
    constructor
    · intro h; exact ⟨h.2,mem_Ioo.mp (mem_filter.mp h.1).1⟩
    · rintro ⟨pp,lo,hi⟩
      have bound := (Nat.le_self_pow (by decide : 2≠0) n).trans_lt lo
      exact ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi⟩,Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))⟩,pp⟩
  have noSquare (q : ℕ) (pp : q.Prime) : q*1≠(n+1)^2 := by
    rw [mul_one]
    intro eq
    have dvd : q∣(n+1)^2 := eq ▸ dvd_refl _
    have le := Nat.le_of_dvd (Nat.succ_pos _) (pp.dvd_of_dvd_pow dvd)
    nlinarith only [eq,le,n2]
  rw [margin_eq big,rows,log_scaled (by decide) noSquare,
    log_scaled (by omega) (no_pair_square (n+1) z)]
  unfold endpoint
  push_cast
  ring_nf

theorem total_margin {a b z : ℕ} (big : 3*firstPair z ≤ a) (order : a ≤ b) :
    ∑ n∈Ico a b, margin n z = endpoint (firstPair z) b - endpoint (firstPair z) a := by
  rw [sum_congr rfl (fun n hn => margin_difference (big.trans (mem_Ico.mp hn).1))]
  rw [sum_Ico_eq_sub _ order,sum_range_sub,sum_range_sub]
  ring

private theorem theta_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => theta (c*(N:ℝ)^2)/(N:ℝ)^2) atTop (𝓝 c) := by
  have inf : Tendsto (fun N : ℕ => c*(N:ℝ)^2) atTop atTop :=
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  have lim := (tendsto_theta_div_atTop.comp inf).mul_const c
  rw [one_mul] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  change theta (c*(N:ℝ)^2)/(c*(N:ℝ)^2)*c = _
  field_simp

/-- Exact asymptotic on blocks of length N starting at kN, for every fixed k ≥ 1. -/
theorem block_margin (z k : ℕ) (hk : 0 < k) :
    Tendsto (fun N : ℕ => (∑ n∈Ico (k*N) ((k+1)*N),margin n z)/(N:ℝ)^2) atTop
      (𝓝 ((2*(k:ℝ)+1)*(1-1/(firstPair z:ℝ)))) := by
  let j : ℝ := firstPair z
  have pos : 0 < j := by dsimp [j]; exact_mod_cast (show 0 < firstPair z by have := (pair_facts z).1; omega)
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have lim := ((theta_scale (c:=((k:ℝ)+1)^2) (by positivity)).sub
      (theta_scale (c:=((k:ℝ)+1)^2/j) (by positivity))).sub
    ((theta_scale (c:=(k:ℝ)^2) (by positivity)).sub (theta_scale (c:=(k:ℝ)^2/j) (by positivity)))
  have value : (((k:ℝ)+1)^2-((k:ℝ)+1)^2/j)-((k:ℝ)^2-(k:ℝ)^2/j)=(2*k+1)*(1-1/j) := by ring
  rw [value] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (3*firstPair z)] with N big
  rw [total_margin (big.trans (Nat.le_mul_of_pos_left N hk)) (Nat.mul_le_mul_right N (Nat.le_succ k))]
  unfold endpoint
  push_cast
  dsimp [j]
  ring_nf

theorem dyadic_margin (z : ℕ) :
    Tendsto (fun N : ℕ => (∑ n∈Ico N (2*N),margin n z)/(N:ℝ)^2) atTop
      (𝓝 (3*(1-1/(firstPair z:ℝ)))) := by
  simpa [show (2:ℝ)+1=3 by norm_num] using block_margin z 1 (by decide)

/-- On each sufficiently large scale the lower-endpoint test itself
certifies a positive margin larger than N for at least one row. -/
theorem positive_in_block (z k : ℕ) (hk : 0 < k) : ∀ᶠ N : ℕ in atTop,
    ∃ n∈Ico (k*N) ((k+1)*N), (k:ℝ)*N < margin n z := by
  have J : (2:ℝ) < firstPair z := by exact_mod_cast (pair_facts z).1
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have val : (k:ℝ) < (2*k+1)*(1-1/(firstPair z:ℝ)) := by
    have h := (div_lt_iff₀ (by linarith : (0:ℝ)<firstPair z)).mpr (show
      (1:ℝ) < (1/2)*(firstPair z:ℝ) by linarith)
    nlinarith only [mul_lt_mul_of_pos_left h (show (0:ℝ)<2*k+1 by positivity)]
  filter_upwards [(block_margin z k hk).eventually (eventually_gt_nhds val),eventually_ge_atTop 1] with N h pos
  change (k:ℝ) < (∑ n∈Ico (k*N) ((k+1)*N),margin n z)/(N:ℝ)^2 at h
  have Npos : (0:ℝ)<N := by exact_mod_cast pos
  have lower := (lt_div_iff₀ (show (0:ℝ)<(N:ℝ)^2 by positivity)).mp h
  by_contra! fail
  have upper := sum_le_sum (s:=Ico (k*N) ((k+1)*N)) fail
  rw [sum_const,Nat.card_Ico,Nat.add_mul,one_mul,Nat.add_sub_cancel_left,nsmul_eq_mul] at upper
  rw [Nat.add_mul,one_mul] at lower
  nlinarith only [lower,upper]

/-- For any fixed divisor d of the relative width, all sufficiently far
windows [m,m+floor(m/d)] contain a row certified with margin > m. -/
theorem positive_in_short_window (z d : ℕ) (hd : 0 < d) : ∀ᶠ m : ℕ in atTop,
    ∃ n∈Icc m (m+m/d), (m:ℝ) < margin n z := by
  let k := 2*d
  have kp : 0 < k := by dsimp [k]; omega
  obtain ⟨B,hB⟩ := eventually_atTop.mp (positive_in_block z k kp)
  filter_upwards [eventually_ge_atTop (k*(B+k+1))] with m large
  let N := m/k+1
  have room : B+k+1 ≤ m/k := (Nat.le_div_iff_mul_le kp).mpr (by simpa [mul_comm] using large)
  have step : m < N*k := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
  have base := Nat.div_mul_le_self m k
  have bound : 2*(m/k) ≤ m/d := (Nat.le_div_iff_mul_le hd).mpr (by
    change m/k*k ≤ m at base
    dsimp [k] at base ⊢
    nlinarith only [base])
  obtain ⟨n,mem,marginPos⟩ := hB N (by dsimp [N]; omega)
  obtain ⟨left,right⟩ := mem_Ico.mp mem
  rw [mul_comm N k] at step
  have top : (k+1)*N ≤ m+m/d+1 := by
    dsimp [N]
    nlinarith only [base,room,bound]
  exact ⟨n,mem_Icc.mpr ⟨step.le.trans left,by omega⟩,
    (show (m:ℝ) ≤ (k:ℝ)*N by exact_mod_cast step.le).trans_lt marginPos⟩

theorem some_positive_row (z : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∃ n∈Ico N (2*N), (N:ℝ) < margin n z := by
  simpa using positive_in_block z 1 (by decide)

#print axioms block_margin
#print axioms positive_in_short_window
#print axioms some_positive_row
#print axioms dyadic_margin
end LocalGoldbach.RowLCM
