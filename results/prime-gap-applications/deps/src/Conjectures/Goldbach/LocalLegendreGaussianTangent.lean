module

public import Conjectures.Goldbach.LocalLegendreGaussianHorizontal

@[expose] public section
namespace LocalLegendre.GaussianTangent
open Finset Filter GaussianHorizontal
open scoped Topology

/-- At the tangent x=n use a prime or twice a prime to obtain an odd norm. -/
def scale (n : ℕ) := if Even n then 1 else 2
def value (n y : ℕ) := n^2+(scale n*y)^2
def ProperPower (m : ℕ) := ∃ a e : ℕ, 2≤a ∧ 2≤e ∧ m=a^e

private theorem units_class (n K : ℕ) :
    ∃ a : Fin (modulus K), a.val.Coprime (modulus K) ∧ ∀ y : ℕ,
      y ≡ a.val [MOD modulus K] → ∀ p≤K, p.Prime → ¬p∣value n y := by
  by_cases even : Even n
  · obtain ⟨a,unit,good⟩ := good_class even K
    exact ⟨a,unit,fun y cls => by simpa [value,scale,even] using (good y cls).2⟩
  let P := (K+2).primesLE
  let r (q : ℕ) := if q=2 then 0 else (q+1)/2*n
  let z := Nat.chineseRemainderOfFinset r id P
    (fun q h => (Nat.mem_primesLE.mp h).2.ne_zero)
    (fun i hi j hj ne => (Nat.mem_primesLE.mp hi).2.coprime_iff_not_dvd.mpr
      (fun d => ne (((Nat.dvd_prime (Nat.mem_primesLE.mp hj).2).mp d).resolve_left (Nat.mem_primesLE.mp hi).2.ne_one)))
  have ze : Even z.val := by
    apply Nat.even_iff.mpr
    simpa only [r,ite_eq_left rfl,Nat.ModEq,id_eq,Nat.zero_mod] using
      z.property 2 (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩)
  obtain ⟨a,unit,good⟩ := good_class ze K
  refine ⟨a,unit,?_⟩
  intro y cls p pk pp dv
  have form : value n y=n^2+(2*y)^2 := by simp [value,scale,even]
  rw [form] at dv
  by_cases two : p=2
  · subst p
    have no := Nat.even_iff.not.mp even
    have eq := Nat.mod_eq_zero_of_dvd dv
    rw [Nat.add_mod,Nat.pow_mod n,Nat.mul_pow] at eq
    have no' : n%2=1 := by omega
    rw [no'] at eq
    omega
  have zp := z.property p (Nat.mem_primesLE.mpr ⟨by omega,pp⟩)
  change z.val ≡ r p [MOD p] at zp
  simp only [r,ite_eq_right two] at zp
  have rr : 2*z.val ≡ n [MOD p] := by
    have m := zp.mul_left 2
    rw [←mul_assoc,show 2*((p+1)/2)=p+1 by have := pp.eq_two_or_odd.resolve_left two; omega] at m
    exact m.trans (by simp [Nat.add_mul,Nat.ModEq])
  have sh := ((rr.pow 2).add_right ((2*y)^2)).dvd_iff (dvd_refl p)
  have div : p∣4*(z.val^2+y^2) := by convert sh.mpr dv using 1; ring
  have cop : ¬p∣4 := by
    intro h
    have := pp.dvd_of_dvd_pow (show p∣2^2 from h)
    exact two (((Nat.dvd_prime Nat.prime_two).mp this).resolve_left pp.ne_one)
  exact (good y cls).2 p pk pp ((pp.dvd_mul.mp div).resolve_left cop)

private theorem separated {a b e n : ℕ} (ab : a<b) (ap : 0<a) (ep : 2≤e)
    (lo : n^2<a^e) : (n+1)^2≤b^e := by
  obtain ⟨j,rfl⟩ : ∃ j, e=j+2 := ⟨e-2,by omega⟩
  have bound : n≤a^(j+1) := by
    have step := Nat.pow_le_pow_right ap (show j+2≤(j+1)*2 by omega)
    rw [pow_mul] at step
    by_contra! fail
    exact (lo.trans_le step).not_ge (Nat.pow_le_pow_left fail.le 2)
  have big := Nat.pow_le_pow_left (show a+1≤b by omega) (j+2)
  have mul := Nat.mul_le_mul_right ((a+1)^2) (Nat.pow_le_pow_left (show a≤a+1 by omega) j)
  have pos := pow_pos ap j
  rw [pow_add] at lo big
  rw [pow_succ] at bound
  nlinarith only [lo,big,mul,pos,bound]

private theorem prime_exponent {m k : ℕ} (power : ProperPower m) (size : m<2^k) :
    ∃ q∈k.primesLE, ∃ b : ℕ, 2≤b ∧ m=b^q := by
  obtain ⟨a,e,ha,he,eq⟩ := power
  let q := e.minFac
  have pp : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨j,jh⟩ := Nat.minFac_dvd e
  change e=q*j at jh
  have pos : 0<j := by by_contra! b; simp [show j=0 by omega] at jh; omega
  have ba : 2≤a^j := ha.trans (by simpa using (Nat.pow_le_pow_right (by omega : 0<a) (show 1≤j from pos)))
  have form : m=(a^j)^q := by rw [eq,←pow_mul,jh,Nat.mul_comm q j]
  have small := (Nat.pow_le_pow_left ba q).trans_lt (form ▸ size)
  have qk : q≤k := by
    by_contra! large
    exact small.not_ge (Nat.pow_le_pow_right (by decide) large.le)
  exact ⟨q,Nat.mem_primesLE.mpr ⟨qk,pp⟩,a^j,ba,form⟩

/-- A complete bound on proper powers in one open square interval. It
makes no assumptions about the shape or prime factors of the integers. -/
theorem power_budget (S : Finset ℕ) {n k : ℕ} (size : (n+1)^2≤2^k)
    (band : ∀ m∈S, n^2 < m ∧ m < (n+1)^2 ∧ ProperPower m) :
    S.card≤k.primeCounting := by
  classical
  have get (m : ℕ) (h : m∈S) :=
    prime_exponent (band m h).2.2 ((band m h).2.1.trans_le size)
  let f (m : ℕ) := if h : m∈S then (get m h).choose else 0
  have spec (m : ℕ) (h : m∈S) : f m∈k.primesLE ∧ ∃ b : ℕ, 2≤b ∧ m=b^(f m) := by
    simpa [f,h] using (get m h).choose_spec
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply card_le_card_of_injOn f (fun m h => (spec m h).1)
  intro m hm v hv eq
  obtain ⟨mem,a,ap,ma⟩ := spec m hm
  obtain ⟨_,b,bp,vb⟩ := spec v hv
  rw [←eq] at vb
  have ep := (Nat.mem_primesLE.mp mem).2.two_le
  have ml := band m hm
  have vl := band v hv
  rw [ma] at ml
  rw [vb] at vl
  rcases lt_trichotomy a b with h|h|h
  · exact (vl.2.1.not_ge (separated h (by omega) ep ml.1)).elim
  · rw [ma,vb,h]
  · exact (ml.2.1.not_ge (separated h (by omega) ep vl.1)).elim

private theorem prime_count : ∀ᶠ k : ℕ in atTop,
    ((4*k).primeCounting:ℝ)*Real.log (4*k:ℕ)≤8*k := by
  have T := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
  obtain ⟨D,hD⟩ := eventually_atTop.mp (T.eventually_lt_const (by norm_num : (1:ℝ)<2))
  filter_upwards [eventually_ge_atTop (⌈max D 2⌉₊+1)] with k hk
  have base : D≤(k:ℝ) := ((le_max_left ..).trans (Nat.le_ceil _)).trans
    (by exact_mod_cast (show ⌈max D 2⌉₊≤k by omega))
  have pos : (1:ℝ)<(4*k:ℕ) := by exact_mod_cast (show 1<4*k by omega)
  have h := hD (4*k:ℕ) (by push_cast; linarith [show (0:ℝ)≤k by positivity])
  change (Nat.primeCounting ⌊((4*k:ℕ):ℝ)⌋₊:ℝ)/(((4*k:ℕ):ℝ)/Real.log (4*k:ℕ))<2 at h
  rw [Nat.floor_natCast] at h
  have lg := Real.log_pos pos
  have h' := (lt_div_iff₀ lg).mp (show ((4*k).primeCounting:ℝ)<(2*((4*k:ℕ):ℝ))/Real.log (4*k:ℕ) by
    rw [mul_div_assoc]; exact (div_lt_iff₀ (div_pos (by linarith) lg)).mp h)
  push_cast at h' ⊢
  linarith

private theorem exponential {k : ℕ} (h : 32≤k) : k^4≤2^k := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ 2]
    nlinarith only [ih,Nat.mul_le_mul_left (k^3) h,Nat.mul_le_mul_left (k^2) h,
      Nat.mul_le_mul_left k h,h]

/-- For every fixed roughness bound, every sufficiently large row contains
many tangent norms at logarithmic-squared displacement, all avoiding
proper powers and the prescribed small prime factors. -/
theorem tangent_supply (K : ℕ) :
    let C := 64*(modulus K).totient
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k≤n → n<2^(k+1) →
      ∃ S : Finset ℕ, 16*(k:ℝ)≤S.card*Real.log (2*C*k:ℕ) ∧
        ∀ y∈S, y.Prime ∧ C*k<y ∧ y≤2*C*k ∧ n^2<value n y ∧
          value n y≤n^2+16*(C*k)^2 ∧ value n y<(n+1)^2 ∧
          (∀ p≤K, p.Prime → ¬p∣value n y) ∧ ¬ProperPower (value n y) := by
  classical
  let M := modulus K
  let F := M.totient
  let C := 64*F
  have mp : 0<M := Nat.mul_pos (by decide) (primorial_pos K)
  have : NeZero M := ⟨mp.ne'⟩
  have fp : 0<F := Nat.totient_pos.mpr mp
  have cp : 0<C := by dsimp [C]; positivity
  have all : ∀ᶠ t : ℕ in atTop, ∀ a : Fin M, a.val.Coprime M →
      (t:ℝ)≤2*(F:ℝ)*∑ y∈slice M a.val 1 t, Real.log (y:ℝ) := by
    apply Filter.eventually_all.mpr
    intro a
    by_cases unit : a.val.Coprime M
    · filter_upwards [mass_in_class unit (by decide : 0<1)] with t h using fun _ => h
    · exact Filter.Eventually.of_forall fun _ h => (unit h).elim
  obtain ⟨D,hD⟩ := eventually_atTop.mp all
  filter_upwards [eventually_ge_atTop (D+4*C+32),prime_count] with k hk count
  intro n nl nh
  let t := C*k
  have kp : 0<k := by omega
  have kt : k≤t := Nat.le_mul_of_pos_left k cp
  have tp : 0<t := kp.trans_le kt
  have room : 16*t^2≤n := by
    have s := Nat.pow_le_pow_left (show 4*C≤k by omega) 2
    have mt := Nat.mul_le_mul_right (k^2) s
    dsimp only [t]
    nlinarith only [mt,exponential (show 32≤k by omega),nl]
  obtain ⟨a,unit,good⟩ := units_class n K
  let B := slice M a.val 1 t
  have memB (y : ℕ) (h : y∈B) : y.Prime ∧ t<y ∧ y≤2*t ∧
      ∀ p≤K, p.Prime → ¬p∣value n y := by
    obtain ⟨bounds,py,cls⟩ := mem_filter.mp h
    obtain ⟨l,u⟩ := mem_Ioc.mp bounds
    exact ⟨py,by simpa using l,u,good y cls⟩
  have rad (y : ℕ) (h : y∈B) : n^2<value n y ∧ value n y≤n^2+16*t^2 ∧ value n y<(n+1)^2 := by
    obtain ⟨py,low,high,_⟩ := memB y h
    have a : 0<scale n ∧ scale n≤2 := by unfold scale; split <;> decide
    have b := Nat.pow_le_pow_left (Nat.mul_le_mul a.2 high) 2
    have c := pow_pos (Nat.mul_pos a.1 py.pos) 2
    dsimp [value]
    constructor <;> first | omega | constructor <;> nlinarith only [b,room]
  let bad := B.filter (fun y => ProperPower (value n y))
  let S := B \ bad
  have kcap : (n+1)^2≤2^(4*k) := by
    have h := Nat.pow_le_pow_left (show n+1≤2^(k+1) from nh) 2
    rw [←pow_mul] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have cBad : bad.card≤(4*k).primeCounting := by
    have inj : Function.Injective (value n) := by
      intro y z h
      have sz : scale n≠0 := by unfold scale; split <;> decide
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero sz)
        (Nat.pow_left_injective (by decide : 2≠0) (Nat.add_left_cancel h))
    rw [←Finset.card_image_of_injective bad inj]
    apply power_budget _ kcap
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨yb,pow⟩ := mem_filter.mp hy
    exact ⟨(rad y yb).1,(rad y yb).2.2,pow⟩
  have cap : (∑ y∈B,Real.log (y:ℝ))≤B.card*Real.log (2*t:ℕ) := by
    calc
      _ ≤ ∑ _y∈B, Real.log ((2*t:ℕ):ℝ) := by
        apply sum_le_sum
        intro y hy
        exact Real.log_le_log (by exact_mod_cast (memB y hy).1.pos) (by exact_mod_cast (memB y hy).2.2.1)
      _ = _ := by simp
  have logcap : Real.log (2*t:ℕ)≤2*Real.log (4*k:ℕ) := by
    have a := Nat.mul_le_mul_right k (show C≤k by omega)
    have b : 2*t≤(4*k)^2 := by dsimp [t]; nlinarith only [a,Nat.zero_le (k^2)]
    have c := Real.log_le_log (by exact_mod_cast (show 0<2*t by omega)) (by exact_mod_cast b : ((2*t:ℕ):ℝ)≤((4*k:ℕ):ℝ)^2)
    simpa only [Real.log_pow,Nat.cast_ofNat] using c
  have pos : 0≤Real.log (2*t:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1≤2*t by omega))
  have loss := (mul_le_mul_of_nonneg_right (by exact_mod_cast cBad : (bad.card:ℝ)≤(4*k).primeCounting) pos).trans
    (mul_le_mul_of_nonneg_left logcap (Nat.cast_nonneg _))
  have total := (hD t (by omega) a unit).trans (mul_le_mul_of_nonneg_left cap (by positivity))
  have supply : 32*(k:ℝ)≤B.card*Real.log (2*t:ℕ) := by
    change ((64*F*k:ℕ):ℝ)≤_ at total
    rw [Nat.cast_mul,Nat.cast_mul] at total
    norm_num only [Nat.cast_ofNat] at total
    apply (le_of_mul_le_mul_left _ (show (0:ℝ)<2*F by exact_mod_cast (show 0<2*F by omega)))
    linarith only [total]
  have card := card_sdiff_add_card_eq_card (show bad⊆B from filter_subset ..)
  change S.card+bad.card=B.card at card
  have sums := congrArg (fun v : ℝ => v*Real.log (2*t:ℕ)) (show (S.card:ℝ)+bad.card=B.card by exact_mod_cast card)
  refine ⟨S,?_,?_⟩
  · rw [mul_assoc 2 C k]
    change 16*(k:ℝ)≤S.card*Real.log (2*t:ℕ)
    nlinarith only [loss,count,supply,sums]
  · intro y hy
    obtain ⟨yb,cl⟩ := mem_sdiff.mp hy
    obtain ⟨pr,yl,yh,r⟩ := memB y yb
    obtain ⟨low,offset,high⟩ := rad y yb
    exact ⟨pr,yl,by change y≤2*C*k; rwa [mul_assoc],low,offset,high,r,fun p => cl (mem_filter.mpr ⟨yb,p⟩)⟩

/-- Discarding ordinates dividing n still leaves a quantitative supply of
primitive lattice points. Their norms only have split odd prime factors. -/
theorem primitive_supply (K : ℕ) :
    let C := 64*(modulus K).totient
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k≤n → n<2^(k+1) →
      ∃ S : Finset ℕ, 12*(k:ℝ)≤S.card*Real.log (2*C*k:ℕ) ∧
        ∀ y∈S, y.Prime ∧ C*k<y ∧ y≤2*C*k ∧ n.Coprime (scale n*y) ∧
          n^2<value n y ∧ value n y≤n^2+16*(C*k)^2 ∧ value n y<(n+1)^2 ∧
          (∀ p≤K, p.Prime → ¬p∣value n y) ∧ ¬ProperPower (value n y) := by
  classical
  let C := 64*(modulus K).totient
  have cp : 0<C := Nat.mul_pos (by decide) (Nat.totient_pos.mpr (Nat.mul_pos (by decide) (primorial_pos K)))
  filter_upwards [tangent_supply K,eventually_ge_atTop (2:ℕ)] with k supply kp
  intro n nl nh
  obtain ⟨B,ct,eligible⟩ := supply n nl nh
  let D := B.filter (·∣n)
  let S := B \ D
  have np : 0<n := (pow_pos (by decide : 0<2) k).trans_le nl
  have sub : D⊆n.primeFactors := by
    intro y h
    obtain ⟨yb,div⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(eligible y yb).1,div,np.ne'⟩
  have pbound : ∏ y∈D,y ≤ n := Nat.le_of_dvd np <|
    (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd n)
  have hlog : (∑ y∈D,Real.log (y:ℝ))≤Real.log n := by
    have nz (y : ℕ) (h : y∈D) : 0<(y:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp (sub h)).1.pos
    rw [←Real.log_prod (fun y h => (nz y h).ne')]
    apply Real.log_le_log (prod_pos nz)
    rw [←Nat.cast_prod]
    exact_mod_cast pbound
  have step : D.card*Real.log (2*C*k:ℕ) ≤ 2*∑ y∈D,Real.log (y:ℝ) := by
    calc
      _ = ∑ _y∈D, Real.log (2*C*k:ℕ) := by simp
      _ ≤ ∑ y∈D, 2*Real.log (y:ℝ) := by
        apply sum_le_sum
        intro y hy
        have h := eligible y (mem_filter.mp hy).1
        have yl : C*k<y := h.2.1
        have sz : 2*C*k≤y^2 := by nlinarith only [yl,Nat.mul_le_mul_left y h.1.two_le]
        have pos : 0<2*C*k := Nat.mul_pos (by omega) (by omega)
        have r := Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast sz : ((2*C*k:ℕ):ℝ)≤(y:ℝ)^2)
        simpa only [Real.log_pow,Nat.cast_ofNat] using r
      _ = _ := by rw [mul_sum]
  have upper := Real.log_le_log (by exact_mod_cast np) (by exact_mod_cast nh.le : (n:ℝ)≤(2:ℝ)^(k+1))
  rw [Real.log_pow] at upper
  have two := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have loss : D.card*Real.log (2*C*k:ℕ)≤4*(k:ℝ) := by
    push_cast at upper
    nlinarith only [step,hlog,upper,mul_le_mul_of_nonneg_left two (show (0:ℝ)≤k+1 by positivity),
      show (1:ℝ)≤k by exact_mod_cast (show 1≤k by omega)]
  have card := card_sdiff_add_card_eq_card (show D⊆B from filter_subset ..)
  change S.card+D.card=B.card at card
  have sums := congrArg (fun t : ℝ => t*Real.log (2*C*k:ℕ)) (show (S.card:ℝ)+D.card=B.card by exact_mod_cast card)
  change 16*(k:ℝ)≤B.card*Real.log (2*C*k:ℕ) at ct
  refine ⟨S,by change 12*(k:ℝ)≤S.card*Real.log (2*C*k:ℕ); nlinarith only [sums,ct,loss],?_⟩
  intro y hy
  obtain ⟨yb,no⟩ := mem_sdiff.mp hy
  obtain ⟨py,lo,hi,rest⟩ := eligible y yb
  have cop : n.Coprime y := (py.coprime_iff_not_dvd.mpr (fun h => no (mem_filter.mpr ⟨yb,h⟩))).symm
  have cs : n.Coprime (scale n) := by
    unfold scale
    split
    · simp
    · exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by rwa [←even_iff_two_dvd])).symm
  exact ⟨py,lo,hi,Nat.Coprime.mul_right cs cop,rest⟩

#print axioms primitive_supply

#print axioms tangent_supply
#print axioms power_budget
end LocalLegendre.GaussianTangent
