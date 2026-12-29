import Conjectures.Goldbach.LocalLegendreFermatResidueWheel
import Conjectures.Goldbach.LocalLegendreFixedWheelLimit

namespace LocalLegendre.FermatAdaptive
open Finset FermatResidueWheel FermatWindow DivisorReadout Filter Real

/-- Trial division on the residue classes which rule out every center. -/
noncomputable def certified (n H L W : ℕ) [NeZero W] : Finset ℕ := by
  classical exact (window n).filter (fun m : ℕ => Rough (n-H) m ∧ IsUnit (m:ZMod W) ∧
    (m:ZMod W)∉ambiguous W (Ioc n (n+L)))

theorem certified_prime {n H L W : ℕ} [NeZero W] (cut : 2≤n-H)
    (budget : (H+L)^2≤2*L*(n+1)+L^2) :
    certified n H L W ⊆ (window n).filter Nat.Prime := by
  classical
  intro m hm
  obtain ⟨win,r,u,c⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨win,(prime_on_clear_class cut win budget u c).mpr r⟩

theorem possible_sites {n L W : ℕ} [NeZero W] (sf : Squarefree W) (odd : ¬2∣W)
    (wsmall : W≤n) {F : Finset ℕ}
    (inc : F⊆(window n).filter (fun m : ℕ => (m:ZMod W)∈ambiguous W (Ioc n (n+L)))) :
    2^W.primeFactors.card*F.card≤3*n*L := by
  let C := Ioc n (n+L)
  let S := ambiguous W C
  have total := (card_le_card inc).trans (row_class_bound n S)
  have single := union_bound sf odd C
  change 2^W.primeFactors.card*S.card≤C.card*W.totient at single
  have size : C.card=L := by simp [C]
  rw [size] at single
  have left := Nat.mul_le_mul_left (2^W.primeFactors.card) total
  rw [←Nat.mul_assoc] at left
  have b := left.trans (Nat.mul_le_mul_right (2*n/W+1) (single.trans (Nat.mul_le_mul_left L (Nat.totient_le W))))
  have cap : W*(2*n/W+1)≤3*n := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm W]; have := Nat.div_mul_le_self (2*n) W; omega
  calc _ ≤ _ := b
       _ = L*(W*(2*n/W+1)) := by ring
       _ ≤ L*(3*n) := Nat.mul_le_mul_left L cap
       _ = _ := by ring

/-- A pointwise bound on genuinely prime positions omitted by the modular test.
Its proof only counts available residue classes in this particular row. -/
theorem missed_bound {n H L W : ℕ} [NeZero W] (sf : Squarefree W) (odd : ¬2∣W)
    (wsmall : W≤n) (cut : 2≤n-H) (budget : (H+L)^2≤2*L*(n+1)+L^2) :
    2^W.primeFactors.card*(((window n).filter Nat.Prime) \ certified n H L W).card≤3*n*L := by
  classical
  let C := Ioc n (n+L)
  let S := ambiguous W C
  have inc : ((window n).filter Nat.Prime) \ certified n H L W ⊆
      (window n).filter (fun m : ℕ => (m:ZMod W)∈S) := by
    intro m hm
    obtain ⟨a,notcert⟩ := mem_sdiff.mp hm
    obtain ⟨win,mp⟩ := mem_filter.mp a
    have low := (mem_Ioc.mp win).1
    have nle := Nat.le_self_pow (by decide : 2≠0) n
    have u : IsUnit (m:ZMod W) := (ZMod.isUnit_iff_coprime ..).mpr
      (mp.coprime_iff_not_dvd.mpr (fun dv => (Nat.le_of_dvd (NeZero.pos W) dv).not_gt (by omega)))
    refine mem_filter.mpr ⟨win,?_⟩
    by_contra absent
    exact notcert (mem_filter.mpr ⟨win,((prime_iff cut win budget).mp mp).1,u,absent⟩)
  exact possible_sites sf odd wsmall inc

def band (k : ℕ) := (Ioc k (2*k)).filter Nat.Prime
def wheel (k : ℕ) := ∏ p∈band k,p
def gain (k : ℕ) := 2^((band k).card/3)

theorem band_spec {k : ℕ} (h : 2≤k) :
    Squarefree (wheel k) ∧ ¬2∣wheel k ∧ (wheel k).primeFactors=band k ∧ wheel k≤4^(2*k) := by
  have pr (p : ℕ) (hp : p∈band k) := (mem_filter.mp hp).2
  have sub : band k⊆(2*k).primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).2,pr p hp⟩
  have dvd : wheel k∣primorial (2*k) := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ id sub
  have fac : (wheel k).primeFactors=band k := Nat.primeFactors_prod pr
  have two : ¬2∣wheel k := by
    intro dv
    have wp : wheel k≠0 := by unfold wheel; exact prod_ne_zero_iff.mpr (fun p hp => (pr p hp).ne_zero)
    have mem := Nat.prime_two.mem_primeFactors dv wp
    rw [fac] at mem
    have low := (mem_Ioc.mp (mem_filter.mp mem).1).1
    omega
  exact ⟨(squarefree_primorial _).squarefree_of_dvd dvd,two,fac,
    (Nat.le_of_dvd (primorial_pos _) dvd).trans (primorial_le_four_pow _)⟩

instance (k : ℕ) : NeZero (wheel k) := ⟨by
  unfold wheel
  exact prod_ne_zero_iff.mpr (fun p hp => (mem_filter.mp hp).2.ne_zero)⟩

theorem parameters {k n : ℕ} (hk : 2≤k) (hn : 4^(2*k)≤n) :
    let A := gain k
    let H := A*n.sqrt
    let L := A^2
    2≤n-H ∧ (H+L)^2≤2*L*(n+1)+L^2 ∧
    A*(((window n).filter Nat.Prime) \ certified n H L (wheel k)).card≤3*n := by
  let A := gain k
  let H := A*n.sqrt
  let L := A^2
  obtain ⟨sf,odd,fac,small⟩ := band_spec hk
  have cnt : (band k).card≤k := by
    exact (card_filter_le ..).trans (by simp; omega)
  have expBound : 2*((band k).card/3)+4≤4*k := by omega
  have powBound := Nat.pow_le_pow_right (by decide : 0<2) expBound
  have L16 : 16*L≤n := by
    change 16*(2^((band k).card/3))^2≤n
    calc _ = 2^(2*((band k).card/3)+4) := by rw [pow_add,←pow_mul]; ring_nf
         _ ≤ 2^(4*k) := powBound
         _ = 4^(2*k) := by rw [show 4=(2:ℕ)^2 by decide,←pow_mul]; congr 1; ring
         _ ≤ n := hn
  have apos : 0<A := Nat.two_pow_pos _
  have lp : 0<L := pow_pos apos _
  have root := Nat.sqrt_le' n
  have hsq : H^2≤L*n := by dsimp [H,L]; rw [mul_pow]; exact Nat.mul_le_mul_left _ root
  have half : 2*H≤n := by
    by_contra! higher
    have q := Nat.pow_le_pow_left higher 2
    have l := Nat.mul_le_mul_right n L16
    nlinarith only [q,l,hsq]
  have cut : 2≤n-H := by omega
  have budget : (H+L)^2≤2*L*(n+1)+L^2 := by
    nlinarith only [hsq,Nat.mul_le_mul_right L half]
  have miss := missed_bound sf odd (small.trans hn) cut budget
  rw [fac] at miss
  have at_least : A^3≤2^(band k).card := by
    dsimp [A,gain]; rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
  have b := (Nat.mul_le_mul_right _ at_least).trans miss
  refine ⟨cut,budget,?_⟩
  apply Nat.le_of_mul_le_mul_right _ lp
  change (A*(_ : ℕ))*L≤3*n*L
  dsimp only [L] at *
  nlinarith only [b]

/-- The extra trial depth grows faster than any fixed power of the scale index.
In the range 16^k ≤ n < 16^(k+1), k is comparable to log n. -/
theorem gain_growth (s : ℕ) : ∀ᶠ k : ℕ in atTop, k^s≤gain k := by
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [LocalGoldbach.LegendreCofactorCount.dyadic_count_lower,
    cast.eventually (GoldbachOC103.eventually_power_log_bound 0 1 (24*((s:ℝ)+1)) 1 2
      (by norm_num) (by norm_num)),(tendsto_log_atTop.comp cast).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with k supply g logbig hk
  let d := (band k).card/3
  have div : (band k).card≤3*d+2 := by dsimp [d]; omega
  have dr : ((band k).card:ℝ)≤3*(d:ℝ)+2 := by exact_mod_cast div
  have kpos : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  change (k:ℝ)≤2*((band k).card:ℝ)*log (2*k) at supply
  change 1≤log (k:ℝ) at logbig
  rw [log_mul (by norm_num) kpos.ne'] at supply
  have bound := g.2
  simp only [rpow_zero,rpow_one,mul_one,one_mul] at bound
  have kp : (k:ℝ)≤4*(3*d+2)*log k := by
    have u := mul_le_mul_of_nonneg_right dr (show 0≤log (2:ℝ)+log k by linarith [log_two_gt_d9])
    have v := mul_le_mul_of_nonneg_left (show log 2≤log (k:ℝ) by linarith [log_two_lt_d9]) (show 0≤3*(d:ℝ)+2 by positivity)
    nlinarith only [supply,u,v]
  have target : (s:ℝ)*log k≤(d:ℝ)*log 2 := by
    have z := mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤log 2 by linarith [log_two_gt_d9]) (Nat.cast_nonneg d)
    by_contra! fail
    have u := mul_lt_mul_of_pos_right (lt_of_le_of_lt z fail) (show 0<log (k:ℝ) by linarith)
    nlinarith only [kp,bound,u,sq_nonneg (log (k:ℝ)-1),logbig]
  have ord : (k:ℝ)^s≤(2:ℝ)^d := by
    apply (log_le_log_iff (pow_pos kpos _) (by positivity)).mp
    rwa [log_pow,log_pow]
  exact_mod_cast ord

/-- Determine the gain scale on both sides. In particular the extra factor
is subpolynomial in n when k is the base-16 logarithm of n. -/
theorem gain_scale : ∀ᶠ k : ℕ in atTop,
    (k:ℝ)≤40*log (gain k)*log k ∧ log (gain k)*log k≤2*k := by
  filter_upwards [LocalGoldbach.LegendreCofactorCount.dyadic_count_lower,
    FermatPairs.interval_cap,gain_growth 1,eventually_ge_atTop (2:ℕ)] with k lo cap grow hk
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have gpos : 0≤log (k:ℝ) := log_nonneg (by exact_mod_cast (show 1≤k by omega))
  have sub : (band k).card≤BrunTitchmarsh.primesBetween k ((k:ℝ)+k) := by
    apply card_le_card
    intro p hp
    obtain ⟨b,pr⟩ := mem_filter.mp hp
    obtain ⟨start,finish⟩ := mem_Ioc.mp b
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by simpa using start.le,?_⟩,pr⟩
    rw [←Nat.cast_add,Nat.floor_natCast]
    simpa [two_mul] using finish
  let r : ℕ := (band k).card
  let d := r/3
  have ld : log (gain k)=(d:ℝ)*log 2 := by
    change log (((2^d:ℕ):ℝ))=_
    rw [Nat.cast_pow,log_pow]; norm_num
  have upp : (r:ℝ)*log k≤5*k :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sub) gpos).trans (cap _ kp)
  have A : 3*d≤r := by dsimp [d]; omega
  have B : r≤3*d+2 := by dsimp [d]; omega
  have dp : 1≤d := by
    by_contra! fail
    have h : d=0 := by omega
    change k^1≤2^d at grow
    rw [h,pow_zero,pow_one] at grow; omega
  have dr : (r:ℝ)≤5*d := by exact_mod_cast (show r≤5*d by omega)
  have l2 := log_le_log (by norm_num : 0<(2:ℝ)) (by exact_mod_cast hk : (2:ℝ)≤k)
  change (k:ℝ)≤2*r*log (2*(k:ℝ)) at lo
  rw [log_mul (by norm_num) kp.ne'] at lo
  have rl : (r:ℝ)*log k≤5*d*log k := mul_le_mul_of_nonneg_right dr gpos
  have dl := mul_le_mul_of_nonneg_right (show (1:ℝ)/2≤log 2 by linarith [log_two_gt_d9])
    (mul_nonneg (Nat.cast_nonneg d) gpos)
  have du := mul_le_mul_of_nonneg_right (show log (2:ℝ)≤1 by linarith [log_two_lt_d9])
    (mul_nonneg (Nat.cast_nonneg d) gpos)
  have three := mul_le_mul_of_nonneg_right (show 3*(d:ℝ)≤r by exact_mod_cast A) gpos
  rw [ld]
  constructor
  · nlinarith only [lo,rl,mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg r),dl]
  · nlinarith only [upp,du,three,Nat.cast_nonneg k (α:=ℝ)]

#print axioms gain_scale
#print axioms gain_growth
#print axioms missed_bound
#print axioms parameters
end LocalLegendre.FermatAdaptive
