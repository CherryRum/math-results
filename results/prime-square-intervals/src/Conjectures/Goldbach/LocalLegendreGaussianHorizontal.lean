module

public import Conjectures.Goldbach.LocalLegendreGaussianPowerResidues
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section
namespace LocalLegendre.GaussianHorizontal
open Finset Filter
open scoped Topology

def line (n : ℕ) := 2*((n-1)/2)
def residue (x : ℕ) := if x^2%5=1 then 71 else 3
def ordinate (x u : ℕ) := 80*u+residue x
def product (x u : ℕ) := ordinate x u * (x^2+(ordinate x u)^2)

private theorem product_congr {x u v q : ℕ} (h : u ≡ v [MOD q]) :
    product x u ≡ product x v [MOD q] :=
  let e := (h.mul_left 80).add_right (residue x)
  e.mul ((e.pow 2).add_left (x^2))

/-- Among four successive parameters, every single prime leaves a value at
which it divides neither the ordinate nor the norm. -/
theorem four {x : ℕ} (xe : Even x) (b q : ℕ) (pq : q.Prime) :
    ∃ j : Fin 4, ¬q∣product x (b+j.val) := by
  by_cases small : q=2 ∨ q=3 ∨ q=5
  · have test : ∀ x b : Fin 30, ∀ q : Fin 6, x.val%2=0 →
        (q.val=2 ∨ q.val=3 ∨ q.val=5) → ∃ j : Fin 4, ¬q.val∣product x (b.val+j.val) := by decide +kernel
    have qd : q∣30 := by rcases small with rfl|rfl|rfl <;> decide
    have xr := Nat.mod_modEq x 30
    have xe' : x%30%2=0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2∣30)]; exact Nat.even_iff.mp xe
    have rr : residue (x%30)=residue x := by
      unfold residue
      rw [show (x%30)^2%5=x^2%5 from (xr.pow 2).of_dvd (by decide : 5∣30)]
    obtain ⟨j,hj⟩ := test ⟨x%30,Nat.mod_lt _ (by decide)⟩ ⟨b%30,Nat.mod_lt _ (by decide)⟩
      ⟨q,by omega⟩ xe' small
    have e : ordinate (x%30) (b%30+j.val) ≡ ordinate x (b+j.val) [MOD 30] := by
      unfold ordinate
      rw [rr]
      exact (((Nat.mod_modEq b 30).add_right j.val).mul_left 80).add_right _
    exact ⟨j,fun h => hj ((e.mul ((xr.pow 2).add (e.pow 2))).dvd_iff qd |>.mpr h)⟩
  · by_contra! every
    let f (u : ℤ) := (80*u+(residue x:ℤ))*((x:ℤ)^2+(80*u+(residue x:ℤ))^2)
    have d (j : Fin 4) : (q:ℤ)∣f ((b:ℤ)+j.val) := by
      simpa only [f,product,ordinate,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
        (Int.natCast_dvd_natCast.mpr (every j))
    have delta : (q:ℤ)∣6*80^3 := by
      convert dvd_sub (dvd_add (d 3) (dvd_mul_of_dvd_right (d 1) 3))
        (dvd_add (dvd_mul_of_dvd_right (d 2) 3) (d 0)) using 1
      norm_num [f]
      ring
    have dd : q∣2^13*3*5^3 := by exact_mod_cast (show (q:ℤ)∣2^13*3*5^3 by norm_num at delta ⊢; exact delta)
    rcases pq.dvd_mul.mp dd with h|h
    · rcases pq.dvd_mul.mp h with h|h
      · exact small (Or.inl ((Nat.dvd_prime Nat.prime_two).mp (pq.dvd_of_dvd_pow h) |>.resolve_left pq.ne_one))
      · exact small (Or.inr (Or.inl ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h |>.resolve_left pq.ne_one)))
    · exact small (Or.inr (Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp (pq.dvd_of_dvd_pow h) |>.resolve_left pq.ne_one)))

def modulus (K : ℕ) := 80*primorial K

/-- A reduced class for the ordinate preserves all of the prescribed
exclusions. The modulus depends only on K, even as the horizontal line moves. -/
theorem good_class {x : ℕ} (xe : Even x) (K : ℕ) :
    ∃ a : Fin (modulus K), a.val.Coprime (modulus K) ∧ ∀ y : ℕ, y ≡ a.val [MOD modulus K] →
      y%80=residue x ∧ ∀ p≤K, p.Prime → ¬p∣x^2+y^2 := by
  let S := (max 80 K).primesLE
  let u (p : ℕ) := if h : p.Prime then ((four xe 0 p h).choose : ℕ) else 0
  let U := Nat.chineseRemainderOfFinset u id S
    (fun i hi => (Nat.mem_primesLE.mp hi).2.ne_zero)
    (fun i hi j hj ne => (Nat.mem_primesLE.mp hi).2.coprime_iff_not_dvd.mpr
      (fun d => ne (((Nat.dvd_prime (Nat.mem_primesLE.mp hj).2).mp d).resolve_left (Nat.mem_primesLE.mp hi).2.ne_one)))
  let v := ordinate x U.val
  have avoid {p : ℕ} (pp : p.Prime) (bound : p≤max 80 K) : ¬p∣product x U.val := by
    have h := (four xe 0 p pp).choose_spec
    have m := U.property p (Nat.mem_primesLE.mpr ⟨bound,pp⟩)
    exact fun d => h (by simpa [u,pp] using ((product_congr m).dvd_iff (dvd_refl p)).mp d)
  have Mpos : 0<modulus K := Nat.mul_pos (by decide) (primorial_pos K)
  let a : Fin (modulus K) := ⟨v%modulus K,Nat.mod_lt _ Mpos⟩
  have av : a.val ≡ v [MOD modulus K] := Nat.mod_modEq ..
  refine ⟨a,?_,?_⟩
  · by_contra bad
    obtain ⟨p,pp,pa,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have bound : p≤max 80 K := by
      rcases pp.dvd_mul.mp pm with h|h
      · exact (Nat.le_of_dvd (by decide : 0<80) h).trans (le_max_left ..)
      · exact (pp.dvd_primorial_iff.mp h).trans (le_max_right ..)
    exact avoid pp bound (dvd_mul_of_dvd_left ((av.dvd_iff pm).mp pa) _)
  · intro y ya
    have yv := ya.trans av
    have rr : residue x<80 := by unfold residue; split <;> decide
    refine ⟨?_,?_⟩
    · calc
        y%80 = v%80 := yv.of_dvd (dvd_mul_right 80 _)
        _ = residue x := by simp [v,ordinate,Nat.mod_eq_of_lt rr]
    · intro p pk pp d
      have dp : p∣modulus K := dvd_mul_of_dvd_right (pp.dvd_primorial_iff.mpr pk) _
      have same := ((yv.pow 2).add_left (x^2)).dvd_iff dp
      exact avoid pp (pk.trans (le_max_right ..)) (dvd_mul_of_dvd_right (same.mp d) _)

def slice (M a A t : ℕ) := (Ioc (A*t) ((A+1)*t)).filter (fun y => y.Prime ∧ y ≡ a [MOD M])

theorem mass_in_class {M a : ℕ} [NeZero M] (unit : a.Coprime M) {A : ℕ} (ap : 0<A) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ) ≤ 2*(M.totient:ℝ)*∑ y∈slice M a A t, Real.log (y:ℝ) := by
  let c : ℝ := (M.totient:ℝ)⁻¹
  let upper := ((A:ℝ)+3/4)*c
  let lower := ((A:ℝ)+1/4)*c
  have cp : 0<c := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M))
  have ar : 0<(A:ℝ) := by exact_mod_cast ap
  have up : 0<(A:ℝ)+1 := by linarith
  have T := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop unit
  have lo := T.eventually_const_lt ((div_lt_iff₀ up).mpr (show upper<c*(A+1) by dsimp [upper]; nlinarith))
  have hi := T.eventually_lt_const ((lt_div_iff₀ ar).mpr (show c*A<lower by dsimp [lower]; nlinarith))
  obtain ⟨D,hD⟩ := eventually_atTop.1 (lo.and hi)
  filter_upwards [eventually_ge_atTop (⌈max D 2⌉₊+1)] with t ht
  have tc : D≤(t:ℝ) := ((le_max_left ..).trans (Nat.le_ceil _)).trans
    (by exact_mod_cast (show ⌈max D 2⌉₊≤t by omega))
  have tp : 0<t := by omega
  have atp : 0<((A*t:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos ap tp
  have bp : 0<(((A+1)*t:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) tp
  have small : t≤A*t := Nat.le_mul_of_pos_left t ap
  have big : A*t≤(A+1)*t := Nat.mul_le_mul_right _ (by omega)
  have l := (lt_div_iff₀ bp).mp ((hD ((A+1)*t:ℕ) (tc.trans (by exact_mod_cast small.trans big))).1)
  have h := (div_lt_iff₀ atp).mp ((hD (A*t:ℕ) (tc.trans (by exact_mod_cast small))).2)
  simp only [Nat.floor_natCast] at l h
  let P (v : ℕ) := (Ioc 0 v).filter (fun y => y.Prime ∧ y ≡ a [MOD M])
  have sub : P (A*t)⊆P ((A+1)*t) := filter_subset_filter _ (Ioc_subset_Ioc_right big)
  have eq : P ((A+1)*t) \ P (A*t)=slice M a A t := by
    apply Finset.ext
    intro y
    rw [Finset.mem_sdiff]
    simp only [P,slice,Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨yp,bound⟩,pr,cls⟩,out⟩
      exact ⟨⟨by by_contra! h; exact out ⟨⟨yp,h⟩,pr,cls⟩,bound⟩,pr,cls⟩
    · rintro ⟨⟨yl,yh⟩,pr,cls⟩
      exact ⟨⟨⟨by omega,yh⟩,pr,cls⟩,fun h => yl.not_ge h.1.2⟩
  have sum := sum_sdiff (f:=fun y : ℕ => Real.log (y:ℝ)) sub
  rw [eq] at sum
  change (∑ y∈slice M a A t, Real.log (y:ℝ)) + _ = _ at sum
  dsimp only [P] at sum
  push_cast at l h
  rw [←mul_assoc,div_mul_cancel₀ _ up.ne'] at l
  rw [←mul_assoc,div_mul_cancel₀ _ ar.ne'] at h
  have diff : c*t ≤ 2*∑ y∈slice M a A t, Real.log (y:ℝ) := by
    dsimp only [upper] at l
    dsimp only [lower] at h
    nlinarith only [l,h,sum]
  have phi : 0<(M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have mult := mul_le_mul_of_nonneg_left diff phi.le
  change (M.totient:ℝ)*((M.totient:ℝ)⁻¹*t)≤_ at mult
  rwa [←mul_assoc,mul_inv_cancel₀ phi.ne',one_mul,←mul_assoc,mul_comm (M.totient:ℝ) 2] at mult

/-- For any fixed bound K, every sufficiently large square annulus contains
a norm on the single specified horizontal line with a prime ordinate and
no prime factor at most K. Positive Mangoldt weight there certifies primality. -/
theorem many_near_square (K H : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∃ S : Finset ℕ, (n.sqrt:ℝ) ≤ 4*(32*((H:ℝ)+1))*(modulus K).totient*S.card*Real.log n ∧
      ∀ y∈S, y.Prime ∧ y%80=residue (line n) ∧
      n^2<(line n)^2+y^2 ∧ (line n)^2+y^2<(n+1)^2 ∧
      H*((line n)^2+y^2-n^2)<n ∧
      (∀ p≤K, p.Prime → ¬p∣(line n)^2+y^2) ∧
      (ArithmeticFunction.vonMangoldt ((line n)^2+y^2)≠0 ↔ ((line n)^2+y^2).Prime) := by
  let J := 32*(H+1)
  have jp : 0<J := by dsimp [J]; omega
  let M := modulus K
  have : NeZero M := ⟨(Nat.mul_pos (by decide : 0<80) (primorial_pos K)).ne'⟩
  have all : ∀ᶠ t : ℕ in atTop, ∀ a : Fin M, a.val.Coprime M →
      (t:ℝ) ≤ 2*(M.totient:ℝ)*∑ y∈slice M a.val (J+1) t, Real.log (y:ℝ) := by
    apply Filter.eventually_all.mpr
    intro a
    by_cases unit : a.val.Coprime M
    · filter_upwards [mass_in_class unit (Nat.succ_pos J)] with t h using fun _ => h
    · exact Filter.Eventually.of_forall (fun _ h => (unit h).elim)
  obtain ⟨T,hT⟩ := eventually_atTop.mp all
  filter_upwards [eventually_ge_atTop ((J*(T+J))^2+10)] with n hn
  let x := line n
  have xl : x<n := by dsimp [x,line]; omega
  have xh : n≤x+2 := by dsimp [x,line]; omega
  have xe : Even x := ⟨(n-1)/2,by dsimp [x,line]; omega⟩
  let d := n^2-x^2
  have ds : d+x^2=n^2 := Nat.sub_add_cancel (Nat.pow_le_pow_left xl.le 2)
  have dlow : n≤d := by nlinarith only [ds,Nat.pow_le_pow_left (show x+1≤n by omega) 2,xl]
  have dhi : d≤4*n := by nlinarith only [ds,Nat.pow_le_pow_left xh 2,xl]
  let s := d.sqrt
  let t := s/J
  have st : J*t≤s := Nat.mul_div_le _ _
  have next : s<J*(t+1) := by
    have := Nat.mod_lt s jp
    have := Nat.mod_add_div s J
    dsimp [t]; rw [mul_add]; omega
  have base : J*(T+J)≤s := Nat.le_sqrt'.mpr (by omega)
  have base' : T+J≤t := (Nat.le_div_iff_mul_le jp).mpr (by simpa [Nat.mul_comm] using base)
  have leT : T≤t := by omega
  obtain ⟨a,unit,good⟩ := good_class xe K
  let S := slice M a.val (J+1) t
  have eligible (y : ℕ) (hy : y∈S) : y.Prime ∧ y%80=residue x ∧
      n^2<x^2+y^2 ∧ x^2+y^2<(n+1)^2 ∧ H*(x^2+y^2-n^2)<n ∧
      (∀ p≤K, p.Prime → ¬p∣x^2+y^2) ∧
      (ArithmeticFunction.vonMangoldt (x^2+y^2)≠0 ↔ (x^2+y^2).Prime) := by
    obtain ⟨bounds,py,cls⟩ := mem_filter.mp hy
    obtain ⟨low,upper⟩ := mem_Ioc.mp bounds
    obtain ⟨r,rough⟩ := good y cls
    have yl : s<y := by rw [mul_add] at next; rw [add_mul] at low; omega
    have yl2 : d<y^2 := Nat.sqrt_lt'.mp yl
    have sq : (J*t)^2≤d := Nat.le_sqrt'.mp st
    have min : n^2<x^2+y^2 := by omega
    have ys := Nat.pow_le_pow_left upper 2
    have delta : x^2+y^2-n^2+n^2=x^2+y^2 := Nat.sub_add_cancel min.le
    have off : x^2+y^2-n^2≤(4*J+4)*t^2 := by nlinarith only [ys,ds,sq,delta]
    have coef : 4*H*(4*J+4)+1≤J^2 := by dsimp [J]; nlinarith only [Nat.zero_le H,Nat.zero_le (H^2)]
    have height : 0<t^2 := pow_pos (by omega : 0<t) 2
    have thin : H*(x^2+y^2-n^2)<n := by
      nlinarith only [Nat.mul_le_mul_left H off,Nat.mul_le_mul_right (t^2) coef,height,sq,dhi]
    have coarse : 4*(4*J+4)≤J^2 := by dsimp [J]; nlinarith only [Nat.zero_le H,Nat.zero_le (H^2)]
    have max : x^2+y^2<(n+1)^2 := by
      nlinarith only [Nat.mul_le_mul_right (t^2) coarse,off,sq,dhi,delta]
    have cub : n+1≤y^3 := by
      have pos := py.two_le
      nlinarith only [dlow,yl2,Nat.mul_le_mul_left (y^2) pos]
    have safe : y%80∈GaussianPowerResidues.safe := by rw [r]; unfold residue; split <;> decide
    have inert : y%4=3 := by
      have h := Nat.mod_mod_of_dvd y (by decide : 4∣80)
      rw [r] at h
      unfold residue at h
      split at h <;> omega
    exact ⟨py,r,min,max,thin,rough,GaussianPowerResidues.annular_signal min max cub py safe (Or.inr inert)⟩
  refine ⟨S,?_,eligible⟩
  have cap : (∑ y∈S, Real.log (y:ℝ))≤S.card*Real.log n := by
    calc
      _ ≤ ∑ _y∈S, Real.log (n:ℝ) := by
        apply sum_le_sum
        intro y hy
        obtain ⟨pr,_,_,hi,_⟩ := eligible y hy
        have yn : y≤n := by
          by_contra! larger
          have sq : (n+1)^2≤y^2 := Nat.pow_le_pow_left larger 2
          omega
        exact Real.log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast yn)
      _ = _ := by simp
  have bound := (hT t leT a unit).trans (mul_le_mul_of_nonneg_left cap (by positivity))
  have size : n.sqrt≤2*J*t := by
    have sn : n.sqrt≤s := Nat.sqrt_le_sqrt dlow
    have ht : J≤J*t := Nat.le_mul_of_pos_right J (by omega)
    rw [mul_add] at next
    nlinarith only [next,sn,ht]
  have sz : (n.sqrt:ℝ)≤2*(J:ℝ)*t := by exact_mod_cast size
  have full := sz.trans (mul_le_mul_of_nonneg_left bound (by positivity))
  dsimp only [J,M] at full
  push_cast at full
  linarith only [full]

theorem near_square (K H : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∃ y : ℕ, y.Prime ∧ y%80=residue (line n) ∧
      n^2<(line n)^2+y^2 ∧ (line n)^2+y^2<(n+1)^2 ∧
      H*((line n)^2+y^2-n^2)<n ∧
      (∀ p≤K, p.Prime → ¬p∣(line n)^2+y^2) ∧
      (ArithmeticFunction.vonMangoldt ((line n)^2+y^2)≠0 ↔ ((line n)^2+y^2).Prime) := by
  filter_upwards [many_near_square K H,eventually_ge_atTop (4:ℕ)] with n h hn
  obtain ⟨S,cap,all⟩ := h
  have pos : 0<n.sqrt := lt_of_lt_of_le (by decide : 0<2) (Nat.le_sqrt'.mpr hn)
  obtain ⟨y,hy⟩ : S.Nonempty := by
    by_contra! empty
    rw [empty] at cap
    simp at cap
    omega
  exact ⟨y,all y hy⟩

theorem rough_annuli (K : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∃ y : ℕ, y.Prime ∧ y%80=residue (line n) ∧
      n^2<(line n)^2+y^2 ∧ (line n)^2+y^2<(n+1)^2 ∧
      (∀ p≤K, p.Prime → ¬p∣(line n)^2+y^2) ∧
      (ArithmeticFunction.vonMangoldt ((line n)^2+y^2)≠0 ↔ ((line n)^2+y^2).Prime) := by
  filter_upwards [near_square K 1] with n h
  obtain ⟨y,py,r,l,u,_,rest⟩ := h
  exact ⟨y,py,r,l,u,rest⟩

/-- Prime ordinates on the selected horizontal line inside the open annulus. -/
def candidates (n : ℕ) := n.primesLE.filter (fun y =>
  y%80=residue (line n) ∧ n^2<(line n)^2+y^2 ∧ (line n)^2+y^2<(n+1)^2)

def bestFactor (n : ℕ) := (candidates n).sup (fun y => ((line n)^2+y^2).minFac)

private theorem in_candidates {n y : ℕ} (py : y.Prime) (r : y%80=residue (line n))
    (lo : n^2<(line n)^2+y^2) (hi : (line n)^2+y^2<(n+1)^2) : y∈candidates n := by
  have yn : y≤n := by
    by_contra! big
    have sq : (n+1)^2≤y^2 := Nat.pow_le_pow_left big 2
    omega
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨yn,py⟩,r,lo,hi⟩

theorem bestFactor_tends_to_infinity : Tendsto bestFactor atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  filter_upwards [rough_annuli K,eventually_ge_atTop (2:ℕ)] with n h low
  obtain ⟨y,py,r,l,u,rough,_⟩ := h
  let m := (line n)^2+y^2
  have one : m≠1 := by dsimp [m]; have := Nat.pow_le_pow_left low 2; omega
  have big : K<m.minFac := by
    by_contra! small
    exact rough m.minFac small (Nat.minFac_prime one) (Nat.minFac_dvd _)
  exact big.le.trans (Finset.le_sup (f:=fun y => ((line n)^2+y^2).minFac) (in_candidates py r l u))

/-- Exact passing threshold on a single row, with no asymptotic assumptions. -/
theorem prime_threshold {n : ℕ} (hn : 2≤n) :
    n<bestFactor n ↔ ∃ y∈candidates n, ((line n)^2+y^2).Prime := by
  rw [bestFactor,Finset.lt_sup_iff]
  apply exists_congr
  intro y
  refine and_congr_right (fun mem => ?_)
  let m := (line n)^2+y^2
  obtain ⟨_,_,lo,hi⟩ := mem_filter.mp mem
  change n^2<m at lo
  change m<(n+1)^2 at hi
  change n<m.minFac ↔ m.Prime
  constructor
  · intro factor
    by_contra bad
    have lim := Nat.minFac_sq_le_self (show 0<m by omega) bad
    exact hi.not_ge ((Nat.pow_le_pow_left factor 2).trans lim)
  · intro prime
    rw [prime.minFac_eq]
    have square : n≤n^2 := by nlinarith only [Nat.mul_le_mul_left n hn]
    omega

#print axioms bestFactor_tends_to_infinity
#print axioms prime_threshold

#print axioms four
#print axioms good_class
#print axioms many_near_square
#print axioms near_square
#print axioms rough_annuli
end LocalLegendre.GaussianHorizontal
