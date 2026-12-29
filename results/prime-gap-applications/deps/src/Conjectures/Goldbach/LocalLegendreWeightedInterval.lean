import Conjectures.Goldbach.LocalLegendreIntervalSieve
import AnalyticNumberTheory.SieveMethods.KuhnSieve
import AnalyticNumberTheory.SieveMethods.KuhnAlmostPrimes

noncomputable section
open Finset Real Filter AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.IntervalSieve

private theorem products {z t : ℝ} (ht : z≤t) :
    ((primeFinsetLT t).filter (fun p : ℕ => (p:ℝ)<z))=primeFinsetLT z := by
  ext p
  simp [mem_primeFinsetLT_iff]
  grind

/-- The rounding loss from tagged prime squares depends on the interval
length and the number of tags, uniformly in the starting point. -/
theorem square_cost : ∃ C : ℝ, 0<C ∧ ∀ a h : ℕ, ∀ {z t : ℝ}, 1≤z → z≤t →
    let M := sievePrimeWindow (primeFinsetLT t) z t
    ((kuhnSquareExceptions (interval a h) M).card:ℝ)≤C*h/sqrt z+t := by
  let F := fun q : ℕ => (q:ℝ)^(-(3/2:ℝ))
  have summ : Summable F := Real.summable_nat_rpow.mpr (by norm_num)
  have nonneg (q : ℕ) : 0≤F q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let C := 1+∑'q,F q
  have cp : 0<C := by have H : 0≤∑'q,F q := tsum_nonneg nonneg; dsimp only [C]; linarith only [H]
  refine ⟨C,cp,?_⟩
  intro a h z t hz ht M
  let A := interval a h
  let S := fun q : ℕ => sieveMultiple A (q^2)
  have sub : kuhnSquareExceptions A M⊆M.biUnion S := by
    intro m hm; obtain ⟨row,q,hq,dvd⟩ := mem_filter.mp hm
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨row,dvd⟩⟩
  have total := (card_le_card sub).trans (card_biUnion_le ..)
  have zp : 0<z := by linarith
  have sqp := Real.sqrt_pos.mpr zp
  have term (q : ℕ) (hq : q∈M) : ((S q).card:ℝ)≤((h:ℝ)/sqrt z)*F q+1 := by
    obtain ⟨mem,zq,_⟩ := mem_filter.mp hq
    have prime := prime_of_mem_primeFinsetLT mem
    have qp : (0:ℝ)<q := by exact_mod_cast prime.pos
    have dpos := pow_pos prime.pos 2
    have small := (abs_le.mp (rem_small a h dpos)).2
    have dens : (datum a h).density (q^2)=1/(q:ℝ)^2 := by
      simp [SieveData.density,datum,ArithmeticFunction.zeta_apply_ne dpos.ne',Nat.cast_pow]
    rw [SieveData.rem,dens] at small
    change ((S q).card:ℝ)-1/(q:ℝ)^2*h≤1 at small
    have mul : (sqrt z)*((q:ℝ)*sqrt q)≤(q:ℝ)^2 := by
      calc _ ≤ sqrt q*((q:ℝ)*sqrt q) := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt zq) (by positivity)
           _ = (q:ℝ)^2 := by nlinarith only [congrArg (fun v : ℝ => (q:ℝ)*v) (Real.sq_sqrt qp.le)]
    have frac := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) h)
      (mul_pos sqp (mul_pos qp (Real.sqrt_pos.mpr qp))) mul
    dsimp only [F]
    rw [Real.rpow_neg qp.le,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add qp,Real.rpow_one,←Real.sqrt_eq_rpow]
    calc _ ≤ (h:ℝ)/(q:ℝ)^2+1 := by rw [div_eq_mul_inv] at small ⊢; linarith only [small]
         _ ≤ h/(sqrt z*((q:ℝ)*sqrt q))+1 := by linarith only [frac]
         _ = _ := by ring
  have sc := sum_le_sum term
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] at sc
  have Msub : M⊆Icc 1 ⌊t⌋₊ := by
    intro q hq
    obtain ⟨mem,_,lt⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(prime_of_mem_primeFinsetLT mem).pos,Nat.le_floor lt.le⟩
  have num : (M.card:ℝ)≤t := (Nat.cast_le.mpr ((card_le_card Msub).trans_eq (by simp))).trans (Nat.floor_le (by linarith))
  have less : (∑q∈M,F q)≤C := by dsimp only [C]; linarith only [summ.sum_le_tsum M (fun q _ => nonneg q)]
  have eq := mul_le_mul_of_nonneg_left less (div_nonneg (Nat.cast_nonneg h) sqp.le)
  have tc : ((kuhnSquareExceptions A M).card:ℝ)≤∑q∈M,((S q).card:ℝ) := by exact_mod_cast total
  change ((kuhnSquareExceptions A M).card:ℝ)≤_
  simp only [div_eq_mul_inv] at eq sc ⊢
  linarith only [tc,sc,eq,num]

/-- Rough P₃ values, with prime factors counted with multiplicity. -/
def roughThree (a h : ℕ) (z : ℝ) :=
  atMostThreeFactors ((interval a h).filter (fun m => m.Coprime (primeProdLT z)))

/-- Uniform weighted estimate before choosing the interval length.
The upper endpoint must be below z^(81/10). -/
theorem weighted_profile : ∃ b C : ℝ, 0<b ∧ 0<C ∧ ∀ᶠ z : ℝ in atTop, ∀ a h : ℕ,
    (a+h:ℕ)<(z^kuhnPrimeExponent)^3 →
    b*h≤((roughThree a h z).card+(5/2:ℝ)*z^kuhnLevel+C*h/sqrt z+z^kuhnPrimeExponent)*log z := by
  obtain ⟨b,bp,floor⟩ := euler_floor
  obtain ⟨C,cp,squares⟩ := square_cost
  refine ⟨kuhnScale/200*b,C,by positivity [kuhnScale_pos],cp,?_⟩
  filter_upwards [kuhn_weighted_sieve massConstant_pos.le (by norm_num : (0:ℝ)<2),eventually_ge_atTop (2:ℝ)] with z W hz
  intro a h upper
  let t := z^kuhnPrimeExponent
  let P := primeFinsetLT t
  let M := sievePrimeWindow P z t
  let D := primeProdLT z
  let A := interval a h
  let G := A.filter (fun m => m.Coprime D)
  let s := datum a h
  have z1 : 1≤z := by linarith
  have zt : z≤t := by simpa using Real.rpow_le_rpow_of_exponent_le z1 (by norm_num [kuhnPrimeExponent] : (1:ℝ)≤kuhnPrimeExponent)
  have t1 := z1.trans zt
  have primes (p : ℕ) (hp : p∈P) := prime_of_mem_primeFinsetLT hp
  have d_eq : sieveProductBelow P z=D := by
    unfold sieveProductBelow sievePrimesBelow; rw [products zt]; rfl
  have v_eq : sieveEulerBelow P s.density z=sieveEulerBelow (primeFinsetLT z) s.density z := by
    unfold sieveEulerBelow; rw [products zt,products (le_refl z)]
  have dist (d : ℕ) (hd : d∣sieveProductBelow P t) : |s.rem d|≤1 := by
    apply rem_small
    exact Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (sieveProductBelow_squarefree primes t).ne_zero)
  have wt := W P s primes (Nat.cast_nonneg h) (sep a h) (mass a h t) (fun _ => 1) (fun _ _ => zero_le_one) dist
  dsimp only at wt
  rw [d_eq,v_eq,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at wt
  have size (m : ℕ) (hm : m∈G) : m≠0 ∧ (m:ℝ)<t^3 := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact ⟨by omega,(Nat.cast_le.mpr hi).trans_lt upper⟩
  have tags (m : ℕ) (hm : m∈G) (cop : m.Coprime D) (q : ℕ) (hq : q∈m.primeFactorsList) (lt : (q:ℝ)<t) : q∈M := by
    obtain ⟨qp,dv⟩ := (Nat.mem_primeFactorsList (size m hm).1).mp hq
    refine mem_filter.mpr ⟨mem_primeFinsetLT_iff.mpr ⟨qp,lt⟩,?_,lt⟩
    by_contra! low
    have bad : q∣m.gcd D := Nat.dvd_gcd dv ((prime_dvd_primeProdLT_iff qp).mpr low)
    rw [cop.gcd_eq_one] at bad
    exact qp.not_dvd_one bad
  have E := kuhn_combinatorial_lower G M D t1 size tags
  have sift : siftedCountOf G D=siftedCountOf A D := by simp [G,siftedCountOf,filter_filter]
  have mult (q : ℕ) : siftedCountOf (sieveMultiple G q) D=siftedCountOf (sieveMultiple A q) D := by
    simp [G,siftedCountOf,sieveMultiple,filter_filter,and_left_comm,and_comm]
  simp_rw [sift,mult] at E
  have sub : kuhnSquareExceptions G M⊆kuhnSquareExceptions A M := by
    intro m hm; obtain ⟨mem,H⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_filter.mp mem).1,H⟩
  have sq := squares a h z1 zt
  have sq' : ((kuhnSquareExceptions G M).card:ℝ)≤C*h/sqrt z+t := (Nat.cast_le.mpr (card_le_card sub)).trans sq
  have rem := Nat.floor_le (Real.rpow_nonneg (by linarith : 0≤z) kuhnLevel)
  have low := floor a h z hz
  let V := sieveEulerBelow (primeFinsetLT z) s.density z
  change kuhnScale/200*((h:ℝ)*V)-5/2*(⌊z^kuhnLevel⌋₊:ℝ)≤(siftedCountOf A D:ℝ)-1/2*∑q∈M, (siftedCountOf (sieveMultiple A q) D:ℝ) at wt
  change _≤((roughThree a h z).card:ℝ) at E
  have gross : kuhnScale/200*((h:ℝ)*V) ≤ (roughThree a h z).card+(5/2:ℝ)*z^kuhnLevel+C*h/sqrt z+t := by
    linarith only [wt,E,sq',rem]
  have lp := log_nonneg z1
  change b≤V*log z at low
  have est := mul_le_mul_of_nonneg_right gross lp
  have cf := mul_le_mul_of_nonneg_left low (mul_nonneg (div_nonneg kuhnScale_pos.le (by norm_num : (0:ℝ)≤200)) (Nat.cast_nonneg h))
  linarith only [est,cf]

theorem weighted_supply : ∃ c A : ℝ, 0<c ∧ 0<A ∧ ∀ᶠ z : ℝ in atTop, ∀ a h : ℕ,
    (a+h:ℕ)<(z^kuhnPrimeExponent)^3 → A*z^kuhnLevel*log z≤h →
      c*h≤((roughThree a h z).card:ℝ)*log z := by
  obtain ⟨b,C,bp,cp,H⟩ := weighted_profile
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (show 0<b/(4*C) by positivity)
  refine ⟨b/2,16/b,by positivity,by positivity,?_⟩
  filter_upwards [H,small,eventually_ge_atTop (2:ℝ)] with z main sm hz
  intro a h upper len
  have zp : 0<z := by linarith
  have z1 : 1≤z := by linarith
  have lp := log_nonneg z1
  change ‖log z‖≤b/(4*C)*‖z^(1/2:ℝ)‖ at sm
  rw [←Real.sqrt_eq_rpow,Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg lp] at sm
  have square : (C*h/sqrt z)*log z≤b*h/4 := by
    have bound := mul_le_mul_of_nonneg_right sm (by positivity : 0≤C*(h:ℝ))
    rw [div_mul_eq_mul_div,(div_le_iff₀ (Real.sqrt_pos.mpr zp))]
    field_simp [cp.ne'] at bound
    linarith only [bound]
  have tags : z^kuhnPrimeExponent≤z^kuhnLevel := Real.rpow_le_rpow_of_exponent_le z1 (by norm_num [kuhnLevel,kuhnPrimeExponent])
  have lower := main a h upper
  have size := mul_le_mul_of_nonneg_right len bp.le
  field_simp [bp.ne'] at size
  linarith only [lower,size,square,mul_le_mul_of_nonneg_right tags lp,
    mul_nonneg (Real.rpow_nonneg zp.le kuhnLevel) lp]

/-- Every sufficiently large row, uniformly for all its subintervals of
length at least A (n+1)^(398/405) log(n+1). The z-roughness and P₃
conditions are imposed simultaneously on each counted integer. -/
theorem weighted_subrows : ∃ c A : ℝ, 0<c ∧ 0<A ∧ ∀ᶠ n : ℕ in atTop, ∀ a h : ℕ,
    n^2≤a → a+h<(n+1)^2 → A*((n:ℝ)+1)^(398/405:ℝ)*log ((n:ℝ)+1)≤h →
    c*h≤((roughThree a h (((n:ℝ)+1)^(20/81:ℝ))).card:ℝ)*log ((n:ℝ)+1) := by
  obtain ⟨c,A,cp,ap,H⟩ := weighted_supply
  have base : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<20/81)).comp base
  refine ⟨c,A,cp,ap,?_⟩
  filter_upwards [grows.eventually H] with n main
  intro a h _ hi len
  let x := (n:ℝ)+1
  let z := x^(20/81:ℝ)
  have xp : 0<x := by dsimp [x]; positivity
  have logid : log z=(20/81:ℝ)*log x := Real.log_rpow xp _
  have logle : log z≤log x := by rw [logid]; linarith only [log_nonneg (show 1≤x by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) n])]
  have height : (z^kuhnPrimeExponent)^3=x^2 := by
    dsimp [z,kuhnPrimeExponent]
    rw [←Real.rpow_mul xp.le,←Real.rpow_mul_natCast xp.le]
    norm_num
  have scale : z^kuhnLevel=x^(398/405:ℝ) := by
    dsimp [z,kuhnLevel]; rw [←Real.rpow_mul xp.le]; norm_num
  have upper : (a+h:ℕ)<(z^kuhnPrimeExponent)^3 := by rw [height]; dsimp [x]; exact_mod_cast hi
  have cost : A*z^kuhnLevel*log z≤h := by
    rw [scale]
    exact (mul_le_mul_of_nonneg_left logle (by positivity)).trans len
  exact (main a h upper cost).trans (mul_le_mul_of_nonneg_left logle (Nat.cast_nonneg _))

#print axioms weighted_subrows
end LocalLegendre.IntervalSieve
