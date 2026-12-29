import Conjectures.Goldbach.LocalLegendreCofactorCount
import Conjectures.Cuts.Task636e1b9182c92dbd48d71a41

namespace LocalGoldbach.LegendreCofactorCount
open Finset Filter Chebyshev

private def primesIn (a b : ℕ) := (Ioc a b).filter Nat.Prime

private theorem dyadic_primes : ∀ᶠ t : ℕ in atTop,
    (t:ℝ) ≤ 2*(primesIn t (2*t)).card*Real.log (2*t) := by
  have ht := tendsto_theta_div_atTop
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((ht.eventually (eventually_lt_nhds
    (show (1:ℝ)<11/10 by norm_num))).and (ht.eventually (eventually_gt_nhds
      (show (9/10:ℝ)<1 by norm_num))))
  filter_upwards [eventually_ge_atTop (max 1 ⌈A⌉₊)] with t ht
  have hpos : (0:ℝ) < t := by exact_mod_cast (le_max_left 1 _).trans ht
  have hAt : A ≤ (t:ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans ht)
  have hhi := (hA (2*t) (by linarith)).2
  have hlo := (hA t hAt).1
  change _ < theta (2*t)/(2*t) at hhi
  change theta t/t < _ at hlo
  have h1 := (lt_div_iff₀ (by positivity)).mp hhi
  have h2 := (div_lt_iff₀ hpos).mp hlo
  have he : primesIn t (2*t) = (2*t).primesLE \ t.primesLE := by
    apply Finset.ext
    intro p
    constructor
    · intro h
      obtain ⟨hi,hpr⟩ := mem_filter.mp h
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,hpr⟩,fun hp => hl.not_ge (Nat.mem_primesLE.mp hp).1⟩
    · intro h
      obtain ⟨hi,hn⟩ := mem_sdiff.mp h
      obtain ⟨hu,hpr⟩ := Nat.mem_primesLE.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge (fun hp => hn (Nat.mem_primesLE.mpr ⟨hp,hpr⟩)),hu⟩,hpr⟩
  have hsum : theta ((2*t:ℕ):ℝ) - theta (t:ℝ) = ∑ p ∈ primesIn t (2*t), Real.log p := by
    rw [he,theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,
      sub_eq_iff_eq_add, sum_sdiff (Nat.primesLE_mono (by omega))]
  have hcard : ∑ p ∈ primesIn t (2*t), Real.log p ≤
      (primesIn t (2*t)).card*Real.log (2*t) := by
    calc _ ≤ ∑ _p ∈ primesIn t (2*t), Real.log (2*t:ℝ) := by
               apply sum_le_sum
               intro p hp
               obtain ⟨hI,hp⟩ := mem_filter.mp hp
               exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (mem_Ioc.mp hI).2)
         _ = _ := by simp
  push_cast at hsum
  linarith

/-- A dyadic lower bound available without unfolding the wheel construction. -/
theorem dyadic_count_lower : ∀ᶠ t : ℕ in atTop,
    (t:ℝ)≤2*((Ioc t (2*t)).filter Nat.Prime).card*Real.log (2*t) := dyadic_primes

private def fiber (n W p : ℕ) := (Ioc (n^2/p) ((n^2+2*n)/p)).filter (fun q => q.Coprime W)
private def cost (n M W a b : ℕ) :=
  ∑ p ∈ (Ioc a b).filter (fun p => p.Coprime M), (fiber n W p).card

private theorem fiber_lower {n W p h : ℕ} (hp : 0 < p) (hW : 0 < W)
    (hroom : p*(h*W+1) ≤ 2*n) : h ≤ (fiber n W p).card := by
  let a := n^2/p
  let g (i : ℕ) := (a/W+1+i)*W+1
  have hh := card_le_card_of_injOn g (s:=range h) (t:=fiber n W p) (by
    intro i hi
    have hi' := mem_range.mp hi
    apply mem_filter.mpr
    have hbase := Nat.div_mul_le_self a W
    have hnext := Nat.lt_div_mul_add hW (a:=a)
    have hstep := Nat.mul_le_mul_right W (show i+1 ≤ h by omega)
    have hlow : a < g i := by dsimp [g]; nlinarith
    have hu : g i ≤ a+(h*W+1) := by dsimp [g]; nlinarith
    have hmul := Nat.mul_le_mul_right p hu
    have hx := Nat.div_mul_le_self (n^2) p
    change a*p ≤ n^2 at hx
    exact ⟨mem_Ioc.mpr ⟨hlow,(Nat.le_div_iff_mul_le hp).mpr (by nlinarith)⟩,
      by dsimp [g]; simp⟩) (by
      intro i _ j _ he
      have hz : (a/W+1+i)*W=(a/W+1+j)*W := by simpa [g] using he
      have := Nat.eq_of_mul_eq_mul_right hW hz
      omega)
  simpa using hh

private theorem band_lower (D W : ℕ) (hD : 0 < D) (hW : 0 < W) :
    ∀ᶠ N : ℕ in atTop, ∀ n z : ℕ, N^3 ≤ n → z ≤ D*N^2 →
      (N:ℝ)^3 ≤ 48*W*Real.log N*cost n (Nat.lcmUpto z) W (D*N^2) (2*(D*N^2)) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp dyadic_primes
  filter_upwards [eventually_ge_atTop (max B (8*D*W))] with N hN
  intro n z hn hz
  have hNb := (le_max_left _ _).trans hN
  have hNW := (le_max_right _ _).trans hN
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hNW
  let t := D*N^2
  let h := N/(4*D*W)
  have hden : 0 < 4*D*W := by positivity
  have hfloor : h*(4*D*W) ≤ N := Nat.div_mul_le_self _ _
  have hrem := Nat.lt_div_mul_add hden (a:=N)
  change N < h*(4*D*W)+4*D*W at hrem
  have hcount : N ≤ 8*D*W*h := by nlinarith
  have hDle : 2*D ≤ N := by nlinarith [Nat.le_mul_of_pos_right (8*D) hW]
  have hroom : (2*t)*(h*W+1) ≤ 2*n := by
    have hu : 2*D*(h*W+1) ≤ 2*N := by nlinarith
    have hh := Nat.mul_le_mul_right (N^2) hu
    dsimp [t]
    nlinarith
  let P := primesIn t (2*t)
  have hb : P.card*h ≤ cost n (Nat.lcmUpto z) W t (2*t) := by
    have hsub : P ⊆ (Ioc t (2*t)).filter (fun p => p.Coprime (Nat.lcmUpto z)) := by
      intro p hp
      obtain ⟨hi,hp⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨hi,hp.coprime_iff_not_dvd.mpr ?_⟩
      intro hd
      have hmem := hp.mem_primeFactors hd (Nat.lcmUpto_ne_zero _)
      rw [Nat.primeFactors_lcmUpto,Nat.mem_primesLE] at hmem
      have := (mem_Ioc.mp hi).1
      omega
    calc _ = ∑ _p ∈ P, h := by simp
         _ ≤ ∑ p ∈ P, (fiber n W p).card := by
               apply sum_le_sum
               intro p hp
               obtain ⟨hi,hp⟩ := mem_filter.mp hp
               exact fiber_lower hp.pos hW ((Nat.mul_le_mul_right _ (mem_Ioc.mp hi).2).trans hroom)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
  have htpos : 0 < t := by dsimp [t]; positivity
  have htN : N ≤ t := by
    dsimp [t]
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans (Nat.le_mul_of_pos_left _ hD)
  have hpr := hB t (hNb.trans htN)
  have hlog : Real.log (2*(t:ℝ)) ≤ 3*Real.log N := by
    have hh : 2*t ≤ N^3 := by dsimp [t]; nlinarith [Nat.mul_le_mul_right (N^2) hDle]
    have h' := Real.log_le_log (show 0 < 2*(t:ℝ) by positivity)
      (show 2*(t:ℝ) ≤ (N:ℝ)^3 by exact_mod_cast hh)
    simpa [Real.log_pow] using h'
  change (t:ℝ) ≤ 2*(P.card:ℝ)*Real.log (2*(t:ℝ)) at hpr
  have hpbound := hpr.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  have hcc : (N:ℝ) ≤ 8*(D:ℝ)*W*h := by exact_mod_cast hcount
  have hco : (P.card:ℝ)*h ≤ (cost n (Nat.lcmUpto z) W t (2*t):ℝ) := by exact_mod_cast hb
  have hln := Real.log_nonneg (by exact_mod_cast hNpos : (1:ℝ) ≤ N)
  have h₁ := mul_le_mul_of_nonneg_right hcc (sq_nonneg (N:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hpbound (by positivity : 0 ≤ 8*(W:ℝ)*h)
  have h₃ := mul_le_mul_of_nonneg_left hco (show 0 ≤ 48*(W:ℝ)*Real.log N by positivity)
  dsimp [t] at h₂
  push_cast at h₂
  nlinarith only [h₁,h₂,h₃]

private theorem cost_add {n M W a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cost n M W a b + cost n M W b c = cost n M W a c := by
  unfold cost
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,filter_union,sum_union]
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  exact (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h₁).1).2

private theorem accumulated (J W : ℕ) (hW : 0 < W) :
    ∀ᶠ N : ℕ in atTop, ∀ n z : ℕ, N^3 ≤ n → z ≤ 8*N^2 →
      J*(N:ℝ)^3 ≤ 48*W*Real.log N*cost n (Nat.lcmUpto z) W (8*N^2) ((8*2^J)*N^2) := by
  induction J with
  | zero => exact Eventually.of_forall fun N n z _ _ => by simp [cost]
  | succ J ih =>
    filter_upwards [ih,band_lower (8*2^J) W (by positivity) hW] with N hprev hband
    intro n z hn hz
    have ha : 8*N^2 ≤ (8*2^J)*N^2 := by
      have := Nat.one_le_pow J 2 (by decide)
      gcongr
      omega
    have hb := hband n z hn (hz.trans ha)
    have hp := hprev n z hn hz
    have hadd := cost_add (n:=n) (M:=Nat.lcmUpto z) (W:=W) ha
      (show (8*2^J)*N^2 ≤ 2*((8*2^J)*N^2) by omega)
    rw [show 8*2^(J+1)*N^2=2*((8*2^J)*N^2) by ring, ← hadd]
    push_cast
    linarith

theorem survivors_upper :
    ∀ᶠ N : ℕ in atTop, ∀ n z : ℕ, N^3 ≤ n → n ≤ 8*N^3 → N ≤ z →
      (survivors n (Nat.lcmUpto z)).card * Real.log N ≤ 40*(N:ℝ)^3 := by
  classical
  have hsmall := ((Real.isLittleO_pow_log_id_atTop (n:=4)).comp_tendsto tendsto_natCast_atTop_atTop).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hsmall,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop 10] with N hpow hlog hN
  intro n z hn hnu hNz
  change 1 ≤ Real.log (N:ℝ) at hlog
  change ‖(Real.log (N:ℝ))^4‖ ≤ 1*‖(N:ℝ)‖ at hpow
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul] at hpow
  let x : ℝ := ((n^2:ℕ):ℝ)
  let y : ℝ := ((2*n:ℕ):ℝ)
  have hNpos : 0 < N := by omega
  have hnpos : 0 < n := (pow_pos hNpos 3).trans_le hn
  have hzpos : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hh := BrunTitchmarsh.siftedSum_le x y (N:ℝ) (by dsimp [x]; positivity) (by dsimp [y]; positivity) hzpos
  rw [BrunTitchmarsh.siftedSum_eq_card] at hh
  have hsub : survivors n (Nat.lcmUpto z) ⊆
      (Icc ⌈x⌉₊ ⌊x+y⌋₊).filter (fun m => ∀ p : ℕ, p.Prime → (p:ℝ) ≤ N → ¬p ∣ m) := by
    intro m hm
    obtain ⟨hi,hc⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · change ⌈((n^2:ℕ):ℝ)⌉₊ ≤ m
      rw [Nat.ceil_natCast]; exact hl.le
    · dsimp [x,y]
      rwa [← Nat.cast_add, Nat.floor_natCast]
    · intro p hp hpn hdiv
      have hpn' : p ≤ N := by exact_mod_cast hpn
      have hdm : p ∣ Nat.lcmUpto z := Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨hp.one_le,hpn'.trans hNz⟩)
      exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hdiv) hdm
  have hcap := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hsub)).trans hh)
    (show 0 ≤ Real.log (N:ℝ) by linarith)
  rw [add_mul,div_mul_cancel₀ _ (show Real.log (N:ℝ) ≠ 0 by linarith)] at hcap
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 1+Real.log (N:ℝ) by linarith)
    (show 1+Real.log (N:ℝ) ≤ 2*Real.log N by linarith) 3
  have herror := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 5*(N:ℝ)*Real.log N by positivity)
  have hN' : (10:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (n:ℝ) ≤ 8*(N:ℝ)^3 := by exact_mod_cast hnu
  dsimp [y] at hcap
  push_cast at hcap
  nlinarith only [hcap,herror,mul_le_mul_of_nonneg_left hpow (show 0 ≤ 40*(N:ℝ) by positivity),
    mul_le_mul_of_nonneg_right hN' (sq_nonneg (N:ℝ)),hn']

/-- The excess survives an arbitrary additional multiple of the natural
short-interval prime-count scale. -/
theorem fixed_wheel_surplus (W B D : ℕ) (hW : 0 < W) :
    ∀ᶠ N : ℕ in atTop, ∀ n z : ℕ, N^3 ≤ n → n ≤ 8*N^3 → N ≤ z → z ≤ 8*N^2 →
      (B*(survivors n (Nat.lcmUpto z)).card:ℕ)*Real.log N+D*(N:ℝ)^3 <
        (cover n z (Nat.lcmUpto z) W).card*Real.log N := by
  let J := 48*W*(40*B+D)+1
  filter_upwards [accumulated J W hW,survivors_upper,eventually_ge_atTop (8*2^J),
    eventually_ge_atTop 2] with N hacc hup hbig hN
  intro n z hn hnu hNz hz
  have ha := hacc n z hn hz
  have hu := hup n z hn hnu hNz
  have hc : cost n (Nat.lcmUpto z) W (8*N^2) (8*2^J*N^2) ≤ (cover n z (Nat.lcmUpto z) W).card := by
    unfold cover cost fiber
    rw [card_sigma]
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
    apply filter_subset_filter
    apply Ioc_subset_Ioc hz
    have hh := Nat.mul_le_mul_right (N^2) hbig
    exact (by nlinarith : (8*2^J)*N^2 ≤ N^3).trans hn
  have hlog := Real.log_pos (show (1:ℝ)<N by exact_mod_cast (show 1 < N by omega))
  have h' : (cost n (Nat.lcmUpto z) W (8*N^2) (8*2^J*N^2):ℝ) ≤
      (cover n z (Nat.lcmUpto z) W).card := by exact_mod_cast hc
  have hf := mul_le_mul_of_nonneg_left h' (show 0 ≤ 48*(W:ℝ)*Real.log N by positivity)
  have hs := mul_le_mul_of_nonneg_left hu (show 0 ≤ 48*(W:ℝ)*B by positivity)
  dsimp [J] at ha
  push_cast at ha ⊢
  apply lt_of_mul_lt_mul_left (a:=48*(W:ℝ)) _ (by positivity)
  nlinarith only [ha,hf,hs,show 0 < (N:ℝ)^3 by positivity]

/-- A fixed cofactor wheel overcounts by any prescribed factor at all sufficiently
large scales in this whole range of first-stage cutoffs. -/
theorem fixed_wheel_limit (W B : ℕ) (hW : 0 < W) :
    ∀ᶠ N : ℕ in atTop, ∀ n z : ℕ, N^3 ≤ n → n ≤ 8*N^3 → N ≤ z → z ≤ 8*N^2 →
      B*(survivors n (Nat.lcmUpto z)).card < (cover n z (Nat.lcmUpto z) W).card := by
  filter_upwards [fixed_wheel_surplus W B 0 hW,eventually_ge_atTop 2] with N h hN
  intro n z hn hnu hl hu
  have hh := h n z hn hnu hl hu
  simp only [Nat.cast_zero,zero_mul,add_zero] at hh
  exact_mod_cast lt_of_mul_lt_mul_right hh (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))

private theorem brackets (n : ℕ) : ∃ k : ℕ, k^3 ≤ n ∧ n < (k+1)^3 := by
  have hex : ∃ k : ℕ, n < (k+1)^3 := ⟨n,by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (n+1)]⟩
  let k := Nat.find hex
  refine ⟨k,?_,Nat.find_spec hex⟩
  cases h : k with
  | zero => simp
  | succ m =>
    have hmin := Nat.find_min hex (m:=m) (by change m < k; omega)
    omega

theorem cube_index_bounds {N n z : ℕ} (h₀ : 1 ≤ N) (hlo : N^3 ≤ n) (hhi : n < (N+1)^3)
    (hzl : z^3 ≤ n^2+2*n) (hzu : n^2+2*n < (z+1)^3) :
    n ≤ 8*N^3 ∧ N^2 ≤ z ∧ z ≤ 8*N^2 := by
  have hupper : n ≤ 8*N^3 := by
    have hh := Nat.pow_le_pow_left (show N+1 ≤ 2*N by omega) 3
    nlinarith
  have hz₁ : N^2 ≤ z := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show z+1 ≤ N^2 by omega) 3
    have hn := Nat.pow_le_pow_left hlo 2
    nlinarith only [hh,hn,hzu]
  have hz₂ : z ≤ 8*N^2 := by
    by_contra! h
    have hl := Nat.pow_le_pow_left h.le 3
    have hh := Nat.pow_le_pow_left hupper 2
    have hh' := Nat.le_self_pow (by decide : 2 ≠ 0) (N^3)
    have hpos := pow_pos (by omega : 0 < N) 6
    nlinarith only [hl,hh,hupper,hh',hpos,hzl]
  exact ⟨hupper,hz₁,hz₂⟩

/-- At the canonical cube-root cutoff, for every sufficiently large square
index the false-positive upper bound overwhelms the entire initial survivor count. -/
theorem canonical_fixed_wheel (W B : ℕ) (hW : 0 < W) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℕ, z^3 ≤ n^2+2*n → n^2+2*n < (z+1)^3 →
      B*(survivors n (Nat.lcmUpto z)).card < (cover n z (Nat.lcmUpto z) W).card := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (fixed_wheel_limit W B hW)
  filter_upwards [eventually_ge_atTop ((A+2)^3)] with n hn
  intro z hzl hzu
  obtain ⟨N,hlo,hhi⟩ := brackets n
  have hAN : A+2 ≤ N := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 3
    exact hhi.not_ge (hh.trans hn)
  have h₀ : 1 ≤ N := by omega
  obtain ⟨hupper,hz₁,hz₂⟩ := cube_index_bounds h₀ hlo hhi hzl hzu
  have hzN := (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans hz₁
  exact hA N (by omega) n z hlo hupper hzN hz₂

#print axioms canonical_fixed_wheel
end LocalGoldbach.LegendreCofactorCount
