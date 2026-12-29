import AnalyticNumberTheory.SieveMethods.LinearSieveQuantitative
import Mathlib.Tactic

/-! Lower linear sieve on an interval with an arbitrary starting point.
The cutoff is strict: primes less than z are removed. -/
noncomputable section
open Finset Real Filter AnalyticNumberTheory.SieveMethods AnalyticNumberTheory.PrimeDistribution

namespace LocalLegendre.IntervalSieve

def interval (a h : ℕ) := Ioc a (a+h)

def rough (a h : ℕ) (z : ℝ) := siftedCount (interval a h) primeProdLT z

def datum (a h : ℕ) : SieveData where
  A := interval a h
  X := h
  prodPrimes := primeProdLT
  prodPrimes_squarefree := primeProdLT_squarefree
  omega := (ArithmeticFunction.zeta : ArithmeticFunction ℕ)
  omega_mult := ArithmeticFunction.isMultiplicative_zeta.natCast
  omega_nonneg_of_prime p hp := by simp [ArithmeticFunction.zeta_apply_ne hp.ne_zero]
  omega_lt_of_prime p hp := by simpa [ArithmeticFunction.zeta_apply_ne hp.ne_zero] using
    (show (1:ℝ)<p by exact_mod_cast hp.one_lt)

private theorem density (a h : ℕ) {d : ℕ} (hd : d≠0) :
    (datum a h).density d=1/(d:ℝ) := by
  simp [SieveData.density,datum,ArithmeticFunction.zeta_apply_ne hd]

theorem multiple_count (a h d : ℕ) :
    (sieveMultiple (interval a h) d).card=(a+h)/d-a/d := by
  let F := fun t : ℕ => (Ioc 0 t).filter (fun m => d ∣ m)
  have sub : F a⊆F (a+h) := by
    intro m hm
    obtain ⟨row,dvd⟩ := mem_filter.mp hm
    obtain ⟨lo,hi⟩ := mem_Ioc.mp row
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,by omega⟩,dvd⟩
  have eqn : sieveMultiple (interval a h) d=F (a+h)\F a := by
    ext m
    simp [sieveMultiple,interval,F]
    omega
  rw [eqn,card_sdiff_of_subset sub]
  simp [F,Nat.Ioc_filter_dvd_card_eq_div]

theorem rem_small (a h : ℕ) {d : ℕ} (hd : 0<d) : |(datum a h).rem d|≤1 := by
  have lo : a/d≤(a+h)/d := Nat.div_le_div_right (by omega)
  have pd : (0:ℝ)<d := by exact_mod_cast hd
  have quot (x : ℕ) : (x/d:ℕ)*(d:ℝ)≤(x:ℝ) ∧ (x:ℝ)<((x/d:ℕ)+1)*(d:ℝ) := by
    constructor
    · exact_mod_cast Nat.div_mul_le_self x d
    · exact_mod_cast (show x<(x/d+1)*d by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ x hd)
  rw [SieveData.rem,density a h hd.ne']
  change |((sieveMultiple (interval a h) d).card:ℝ)-1/d*h|≤1
  rw [multiple_count,Nat.cast_sub lo,abs_le]
  have x := quot (a+h)
  push_cast at x
  obtain ⟨l,r⟩ := quot a
  constructor <;> field_simp [pd] <;> nlinarith only [x.1,x.2,l,r]

def massConstant : ℝ := 2*(mertensOneBound+log 2)

theorem massConstant_pos : 0<massConstant := by
  unfold massConstant
  positivity [mertensOneBound_pos,Real.log_pos (by norm_num : (1:ℝ)<2)]

private theorem strict_mass {t : ℝ} (ht : 2≤t) :
    abs ((∑p∈primeFinsetLT t,log p/p)-log t) ≤ mertensOneBound+log 2 := by
  have sm {s S : Finset ℕ} (sub : s⊆S) :
      (∑p∈s,log p/p)≤∑p∈S,log p/p := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p _ _
    cases p with
    | zero => simp
    | succ p => apply div_nonneg (log_nonneg (by exact_mod_cast Nat.succ_pos p)) (by positivity)
  have left : primeFinset (t/2)⊆primeFinsetLT t := by
    intro p hp
    obtain ⟨pp,b⟩ := mem_primeFinset_iff.mp hp
    exact mem_primeFinsetLT_iff.mpr ⟨pp,by linarith⟩
  have right : primeFinsetLT t⊆primeFinset t := filter_subset ..
  have L := (abs_le.mp (abs_mertens_one_sub_log_le (x:=t/2) (by linarith))).1
  have U := (abs_le.mp (abs_mertens_one_sub_log_le (x:=t) (by linarith))).2
  rw [Real.log_div (by linarith) (by norm_num)] at L
  change -_≤(∑p∈primeFinset (t/2),log p/p)-_ at L
  change (∑p∈primeFinset t,log p/p)-_≤_ at U
  rw [abs_le]
  constructor <;> linarith only [L,U,sm left,sm right,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]

theorem mass (a h : ℕ) (z : ℝ) :
    SieveLogMassBounds (primeFinsetLT z) (datum a h).density 2 z massConstant massConstant := by
  intro u v hu huv hv
  have eqn : (primeFinsetLT z).filter (fun p : ℕ => u≤p ∧ (p:ℝ)<v)=primeFinsetLT v\primeFinsetLT u := by
    ext p
    simp [mem_primeFinsetLT_iff]
    grind
  rw [eqn,log_div (by linarith) (by linarith)]
  have wt (p : ℕ) (hp : p∈primeFinsetLT v\primeFinsetLT u) :
      (datum a h).density p * log p=log p/p := by
    rw [density a h (prime_of_mem_primeFinsetLT (mem_sdiff.mp hp).1).ne_zero]
    ring
  rw [sum_congr rfl wt]
  have add := sum_sdiff (f:=fun p : ℕ => log p/p) (primeFinsetLT_mono huv)
  obtain ⟨u₁,u₂⟩ := abs_le.mp (strict_mass hu)
  obtain ⟨v₁,v₂⟩ := abs_le.mp (strict_mass (hu.trans huv))
  change -massConstant≤_ ∧ _≤massConstant
  unfold massConstant
  constructor <;> linarith only [u₁,u₂,v₁,v₂,add]

theorem sep (a h : ℕ) {z : ℝ} (p : ℕ) (hp : p∈primeFinsetLT z) :
    (datum a h).density p≤1-1/(2:ℝ) := by
  have pp := prime_of_mem_primeFinsetLT hp
  rw [density a h pp.ne_zero]
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (by exact_mod_cast pp.two_le)).trans_eq (by norm_num)

theorem euler_floor : ∃ b : ℝ, 0<b ∧ ∀ a h : ℕ, ∀ z : ℝ, 2≤z →
    b ≤ sieveEulerBelow (primeFinsetLT z) (datum a h).density z * log z := by
  let J := exp (2*linearSieveEulerConstant massConstant 2)
  have jp : 0<J := exp_pos _
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨log 2/J,by positivity,?_⟩
  intro a h z hz
  let P := primeFinsetLT z
  let s := datum a h
  have pp (p : ℕ) (hp : p∈P) := prime_of_mem_primeFinsetLT hp
  have hg (p : ℕ) (hp : p∈P) := And.intro (s.density_nonneg_of_prime (pp p hp)) (sep a h p hp)
  have H := (sieveEulerBelow_ratio_comparison (by norm_num : (2:ℝ)≤2) hz
    (fun p hp => (pp p hp).one_lt.le) (by norm_num : (0:ℝ)<2) hg massConstant_pos.le massConstant_pos.le (mass a h z)).1
  have empty : P.filter (fun p : ℕ => (p:ℝ)<2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm,lt⟩ := mem_filter.mp hp
    exact lt.not_ge (by exact_mod_cast (pp p hm).two_le)
  have first : sieveEulerBelow P s.density 2=1 := by rw [sieveEulerBelow,empty,Finset.prod_empty]
  let V := sieveEulerBelow P s.density z
  have vp : 0<V := sieveEulerBelow_pos P (fun p hp => s.density_lt_one_of_prime (pp p hp)) _
  change sieveEulerBelow P s.density 2 / V ≤ J*(log z/log 2) at H
  rw [first] at H
  have hh := (div_le_iff₀ vp).mp H
  field_simp [lp.ne'] at hh
  change log 2/J≤V*log z
  apply (div_le_iff₀ jp).mpr
  linarith only [hh]

private theorem rem_sum (a h : ℕ) {y : ℝ} (hy : 0≤y) (z : ℝ) :
    let P := sieveProductBelow (primeFinsetLT z) z
    (∑ d∈P.divisors.filter (fun d : ℕ => (d:ℝ)<y),|(datum a h).rem d|)≤y := by
  intro P
  let D := P.divisors.filter (fun d : ℕ => (d:ℝ)<y)
  have sub : D⊆Icc 1 ⌊y⌋₊ := by
    intro d hd
    obtain ⟨dv,lt⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors dv,(Nat.le_floor_iff hy).mpr lt.le⟩
  have est := sum_le_sum (s:=D) (fun d hd => rem_small a h (Nat.pos_of_mem_divisors (mem_filter.mp hd).1))
  simp only [sum_const,nsmul_eq_mul,mul_one] at est
  have count : D.card≤⌊y⌋₊ := (card_le_card sub).trans_eq (by simp)
  exact est.trans ((Nat.cast_le.mpr count).trans (Nat.floor_le hy))

private theorem product_eq (z : ℝ) : sieveProductBelow (primeFinsetLT z) z=primeProdLT z := by
  unfold sieveProductBelow sievePrimesBelow primeProdLT
  rw [filter_eq_self.mpr (fun p hp => (mem_primeFinsetLT_iff.mp hp).2)]

/-- The linear-sieve lower bound with uniform rounding loss at most y,
independent of the location of the interval. -/
theorem uniform_profile : ∃ b c : ℝ, 0<b ∧ 0<c ∧ ∀ᶠ y : ℝ in atTop,
    ∀ z : ℝ, 2≤z → z≤y → ∀ a h : ℕ,
    let f := linearSieveLower (log y / log z)
    let e := c*(log (log y))^(-(3/10:ℝ))
    0≤f-e → b*h*(f-e) ≤ ((rough a h z:ℝ)+y)*log z := by
  obtain ⟨c,cp,H⟩ := linearSieve_quantitative_bounds massConstant_pos.le (by norm_num : (0:ℝ)<2)
    (by norm_num : (0:ℝ)≤1)
  obtain ⟨b,bp,V⟩ := euler_floor
  have small := (isLittleO_log_rpow_rpow_atTop 5 (by norm_num : (0:ℝ)<1)).bound
    (show (0:ℝ)<1/massConstant by positivity [massConstant_pos])
  refine ⟨b,c,bp,cp,?_⟩
  filter_upwards [H,tendsto_log_atTop.eventually small,tendsto_log_atTop.eventually_gt_atTop (1:ℝ)] with y main sm hy
  have lp := log_pos hy
  change ‖(log (log y))^(5:ℝ)‖≤1/massConstant*‖(log y)^(1:ℝ)‖ at sm
  rw [Real.rpow_ofNat,Real.rpow_one,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by linarith)] at sm
  have dim : massConstant≤1*log y/(log (log y))^5 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have := mul_le_mul_of_nonneg_left sm massConstant_pos.le
    rw [←mul_assoc,mul_one_div_cancel massConstant_pos.ne',one_mul] at this
    simpa only [one_mul] using this
  intro z hz hzy a h f e pos
  have hmain := (main (datum a h) (primeFinsetLT z) (fun _ hp => prime_of_mem_primeFinsetLT hp)
    (Nat.cast_nonneg h) (sep a h) massConstant_pos.le dim hz hzy (mass a h z)).1
  rw [product_eq] at hmain
  let R := ∑d∈(primeProdLT z).divisors.filter (fun d : ℕ => (d:ℝ)<y),|(datum a h).rem d|
  change (h:ℝ)*sieveEulerBelow _ _ z*(f-e)-R≤(rough a h z:ℝ) at hmain
  have rr := rem_sum a h (show 0≤y by linarith) z
  dsimp only at rr
  rw [product_eq] at rr
  change R≤y at rr
  have m : (h:ℝ)*sieveEulerBelow (primeFinsetLT z) (datum a h).density z*(f-e)≤(rough a h z:ℝ)+y := by
    linarith only [hmain,rr]
  have left := mul_le_mul_of_nonneg_right (V a h z hz) (mul_nonneg (Nat.cast_nonneg h) pos)
  have right := mul_le_mul_of_nonneg_right m (log_nonneg (by linarith : 1≤z))
  linarith only [left,right]

/-- Fix any exponents 2 < u < v, u ≤ 4. Every interval of length at least
z^v has at least c times its length divided by log z unsieved integers. -/
theorem all_intervals {u v : ℝ} (hu : 2<u) (hu4 : u≤4) (huv : u<v) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ z : ℝ in atTop, ∀ a h : ℕ, z^v≤h →
      c*h ≤ (rough a h z:ℝ)*log z := by
  obtain ⟨b,C,bp,cp,profile⟩ := uniform_profile
  let f := linearSieveLower u
  have fp : 0<f := by
    dsimp only [f]
    rw [linearSieveLower_eq_of_le_four ⟨hu.le,hu4⟩]
    have := log_pos (by linarith : 1<u-1)
    positivity
  let c := b*f/4
  have cpos : 0<c := by dsimp [c]; positivity
  have yp := tendsto_rpow_atTop (by linarith : 0<u)
  have ll := tendsto_log_atTop.comp (tendsto_log_atTop.comp yp)
  have zero := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/10)).comp ll
  have tiny := zero.eventually (gt_mem_nhds (show (0:ℝ)<f/(2*C) by positivity))
  have logs := (isLittleO_log_rpow_atTop (sub_pos.mpr huv)).bound cpos
  refine ⟨c,cpos,?_⟩
  filter_upwards [yp.eventually profile,tiny,logs,eventually_ge_atTop (2:ℝ)] with z main small rem hz
  intro a h len
  have zp : 0<z := by linarith
  have hl := log_pos (by linarith : 1<z)
  have zy : z≤z^u := by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤z) (by linarith : (1:ℝ)≤u)
  have ratio : log (z^u)/log z=u := by rw [Real.log_rpow zp]; field_simp
  let e := C*(log (log (z^u)))^(-(3/10:ℝ))
  change (log (log (z^u)))^(-(3/10:ℝ))<f/(2*C) at small
  have ehalf : e≤f/2 := by
    dsimp [e]
    linarith only [(lt_div_iff₀ (by positivity)).mp small]
  have lower := main z hz zy a h
  dsimp only at lower
  rw [ratio] at lower
  change 0≤f-e → b*h*(f-e)≤((rough a h z:ℝ)+z^u)*log z at lower
  have m := lower (by linarith)
  change ‖log z‖≤c*‖z^(v-u)‖ at rem
  rw [Real.norm_of_nonneg hl.le,Real.norm_of_nonneg (Real.rpow_nonneg zp.le _)] at rem
  have budget : z^u*log z≤c*h := by
    calc _ ≤ z^u*(c*z^(v-u)) := mul_le_mul_of_nonneg_left rem (by positivity)
         _ = c*(z^u*z^(v-u)) := by ring
         _ = c*z^v := by rw [←Real.rpow_add zp]; ring_nf
         _ ≤ c*h := mul_le_mul_of_nonneg_left len cpos.le
  have prod := mul_le_mul_of_nonneg_left ehalf (mul_nonneg bp.le (Nat.cast_nonneg h))
  dsimp only [c] at budget ⊢
  linarith only [m,budget,prod]

/-- Every sufficiently large square row has a uniform supply at every fixed
cutoff exponent 1/v with 2 < v ≤ 4. -/
theorem square_supply {v : ℝ} (hv : 2<v) (hv4 : v≤4) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      c*n ≤ (rough (n^2) (2*n) ((n:ℝ)^(1/v)):ℝ)*log n := by
  obtain ⟨c,cp,H⟩ := all_intervals (u:=(2+v)/2) (v:=v) (by linarith) (by linarith) (by linarith)
  have vp : 0<v := by linarith
  have top := (tendsto_rpow_atTop (show (0:ℝ)<1/v by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨c,cp,?_⟩
  filter_upwards [top.eventually H,eventually_ge_atTop (2:ℕ)] with n row hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have len : ((n:ℝ)^(1/v))^v≤(2*n:ℕ) := by
    rw [←Real.rpow_mul np.le,one_div_mul_cancel vp.ne',Real.rpow_one]
    exact_mod_cast (show n≤2*n by omega)
  have L := row (n^2) (2*n) len
  change c*(2*n:ℕ)≤_*log ((n:ℝ)^(1/v)) at L
  rw [Real.log_rpow np] at L
  simp only [Function.comp_apply] at L
  push_cast at L
  have lp := log_nonneg (show (1:ℝ)≤n by exact_mod_cast (by omega : 1≤n))
  have lg : 1/v*log n≤log n := mul_le_of_le_one_left lp ((div_le_one vp).mpr (by linarith))
  have up := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) (rough (n^2) (2*n) ((n:ℝ)^(1/v))))
  linarith only [L,up,mul_nonneg cp.le np.le]

/-- Each fixed power band has uniformly positive reciprocal prime mass. -/
theorem band_mass {w : ℝ} (hw : 1<w) : ∀ᶠ z : ℝ in atTop,
    (w-1)/(2*w) ≤ ∑p∈(primeFinsetLT (z^w)).filter (fun p : ℕ => z≤p),1/(p:ℝ) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_ge_atTop (2*massConstant/(w-1))] with z hz big
  have zp : 0<z := by linarith
  have lp := log_pos (by linarith : 1<z)
  have wp : 0<w := by linarith
  have zy : z≤z^w := by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤z) hw.le
  let P := (primeFinsetLT (z^w)).filter (fun p : ℕ => z≤p)
  have m := (mass 0 0 (z^w) z (z^w) hz zy le_rfl).1
  have eqn : (primeFinsetLT (z^w)).filter (fun p : ℕ => z≤p ∧ (p:ℝ)<z^w)=P := by
    ext p; simp [P,mem_primeFinsetLT_iff]; tauto
  rw [eqn,log_div (Real.rpow_pos_of_pos zp _).ne' zp.ne',log_rpow zp] at m
  have local_bound (p : ℕ) (hp : p∈P) :
      (datum 0 0).density p*log p≤1/(p:ℝ)*(w*log z) := by
    obtain ⟨mem,_⟩ := mem_filter.mp hp
    obtain ⟨prime,lt⟩ := mem_primeFinsetLT_iff.mp mem
    rw [density 0 0 prime.ne_zero,←log_rpow zp]
    exact mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast prime.pos) lt.le) (by positivity)
  have cap := sum_le_sum local_bound
  rw [←sum_mul] at cap
  apply (div_le_iff₀ (by positivity : 0<2*w)).mpr
  apply le_of_mul_le_mul_right (a:=log z) _ lp
  have large := (div_le_iff₀ (by linarith : 0<w-1)).mp big
  change _≤(∑p∈P,1/(p:ℝ))*(2*w)*log z
  linarith only [large,m,cap]

#print axioms square_supply
end LocalLegendre.IntervalSieve
