import A111252
/-!
Applications to labelled square intervals. Mathematical research of Yulin Liu,
with OpenAI Codex assistance in finding applications, developing proofs and testing.
The imported analytic core, licensing notices and sources are those of squares-v1.1.0.
See README.md for prior work, definitions, credits and scope.
-/
/- Bridges to the version of primePi used in the self-contained file. -/
namespace AnalyticNumberTheory.PrimeDistribution
open Filter
open scoped Topology
theorem primePi_natCast (n : ℕ) : primePi (n : ℝ) = (Nat.primeCounting n : ℝ) := by
  simp only [primePi, Nat.floor_natCast]

theorem tendsto_primePi_mul_log_div_atTop :
    Tendsto (fun x : ℝ => primePi x * Real.log x / x) atTop (𝓝 1) := by
  have a := Nat.isEquivalent_primeCounting
  rw [Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')] at a
  apply a.congr'
  filter_upwards with x
  simp only [Pi.div_apply, primePi, div_div_eq_mul_div]
end AnalyticNumberTheory.PrimeDistribution

/- LabelCount -/
section
open Finset Filter
open scoped Topology Classical
noncomputable section
namespace LabelCount

set_option maxHeartbeats 1300000

/-- Prime labels of square intervals, in a fixed reduced progression. -/
def labels (a m t : ℕ) := (Ioc 0 t).filter fun q => q.Prime ∧ q ≡ a [MOD m]
def band (a m N : ℕ) := labels a m (4*N) \ labels a m (2*N)
variable {a m N c : ℕ}

lemma in_band {q : ℕ} (h : q ∈ band a m N) :
    q.Prime ∧ q ≡ a [MOD m] ∧ 2*N < q ∧ q ≤ 4*N := by
  obtain ⟨j,k⟩ := mem_sdiff.mp h
  obtain ⟨l,u,v⟩ := mem_filter.mp j
  exact ⟨u,v,lt_of_not_ge (fun i => k (mem_filter.mpr ⟨mem_Ioc.mpr ⟨u.pos,i⟩,u,v⟩)),
    (mem_Ioc.mp l).2⟩

lemma scaled [NeZero m] (ha : a.Coprime m) (hc : 0 < c) :
    Tendsto (fun N : ℕ => ((labels a m (c*N)).card:ℝ)*Real.log N/N)
      atTop (𝓝 ((m.totient:ℝ)⁻¹ * c)) := by
  have cp : 0 < (c:ℝ) := by exact_mod_cast hc
  have t : Tendsto (fun N : ℕ => ((c*N:ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_mul] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop cp
  have u := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp t
  simp only [Function.comp_def,Nat.floor_natCast] at u
  have l := Real.tendsto_log_atTop.comp t
  have h := (tendsto_const_nhds (x := Real.log c)).div_atTop l
  have g := (tendsto_const_nhds (x := (1:ℝ))).sub h
  have b := (u.mul g).mul_const (c:ℝ)
  rw [sub_zero,mul_one] at b
  apply b.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hn
  have v : (1:ℝ) < N := by exact_mod_cast hn
  have w : (1:ℝ) < (c:ℝ)*N := by exact_mod_cast (show 1 < c*N by nlinarith)
  have z := Real.log_pos w
  change ((labels a m (c*N)).card:ℝ)*Real.log (↑(c*N:ℕ))/↑(c*N:ℕ) *
    (1-Real.log c / Real.log (↑(c*N:ℕ))) * c = _
  rw [Nat.cast_mul]
  have eq := Real.log_mul cp.ne' (by linarith : (N:ℝ) ≠ 0)
  field_simp
  rw [eq]
  ring

lemma bandLimit [NeZero m] (ha : a.Coprime m) :
    Tendsto (fun N => ((band a m N).card:ℝ)*Real.log N/N)
      atTop (𝓝 (2/(m.totient:ℝ))) := by
  have b := (scaled ha (by decide : 0 < 4)).sub (scaled ha (by decide : 0 < 2))
  convert b using 1
  · ext N
    have sub : labels a m (2*N) ⊆ labels a m (4*N) := by
      intro q h
      obtain ⟨j,k⟩ := mem_filter.mp h
      obtain ⟨l,u⟩ := mem_Ioc.mp j
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,by omega⟩,k⟩
    unfold band
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
    ring
  · push_cast
    ring

end LabelCount
end
end

/- RichLabels -/
section
/-! Filter prime labels by the proved all-subinterval exceptional set. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RichLabels
open LabelCount LocalLegendre.Hybrid LocalLegendre.Spectral
set_option maxHeartbeats 1500000

def good (N : ℕ) := (band 1 1 N).filter fun q => abundant N (q / 2 - N) (1/27500)
def bad (N : ℕ) := (range N).filter fun i => ¬ abundant N i (1/27500)

lemma index {N q : ℕ} (_hn : 1 ≤ N) (hq : q ∈ band 1 1 N) :
    q.Prime ∧ 2*(q/2)+1 = q ∧ N ≤ q/2 ∧ q/2 < 2*N ∧ q/2-N < N := by
  obtain ⟨p,_,h,u⟩ := in_band hq
  have := p.eq_two_or_odd
  exact ⟨p,by omega,by omega,by omega,by omega⟩

lemma bound {N : ℕ} (hn : 1 ≤ N) :
    (band 1 1 N).card ≤ (good N).card + (bad N).card := by
  have le : (band 1 1 N \ good N).card ≤ (bad N).card := by
    apply card_le_card_of_injOn (fun q => q/2-N)
    · intro q h
      obtain ⟨j,k⟩ := mem_sdiff.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (index hn j).2.2.2.2,
        fun v => k (mem_filter.mpr ⟨j,v⟩)⟩
    intro q h r g eq
    obtain ⟨_,l,a,_,_⟩ := index hn (mem_sdiff.mp h).1
    obtain ⟨_,u,b,_,_⟩ := index hn (mem_sdiff.mp g).1
    change q/2-N = r/2-N at eq
    omega
  rw [card_sdiff_of_subset (show good N ⊆ band 1 1 N from filter_subset _ _)] at le
  omega

theorem many : ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ (good N).card * log N := by
  have t := bandLimit (a:=1) (m:=1) (by decide)
  have t' : Tendsto (fun N => ((band 1 1 N).card:ℝ)*log N/N) atTop (𝓝 2) := by simpa using t
  have l := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<21/100)).tendsto_div_nhds_zero
  filter_upwards [t'.eventually (lt_mem_nhds (by norm_num : (3:ℝ)/2<2)),
    (l.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    abundant_bound (e:=1/27500) (by norm_num) (by norm_num),eventually_gt_atTop (1:ℕ)]
    with N h g a hn
  have hp : 0 < (N:ℝ) := by positivity
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  rw [show loss (1/27500)=79/100 by unfold loss; norm_num] at a
  change ((bad N).card:ℝ) ≤ (N:ℝ)^(79/100:ℝ) at a
  change log N/(N:ℝ)^(21/100:ℝ)<1/2 at g
  have cost : ((bad N).card:ℝ)*log N ≤ N/2 := by
    apply (mul_le_mul_of_nonneg_right a hl.le).trans
    have gl := (div_lt_iff₀ (by positivity : 0 < (N:ℝ)^(21/100:ℝ))).mp g
    apply (mul_le_mul_of_nonneg_left gl.le (by positivity : 0 ≤ (N:ℝ)^(79/100:ℝ))).trans
    rw [mul_left_comm,←rpow_add hp, show (79/100:ℝ)+21/100=1 by norm_num,rpow_one]
    linarith
  have hb : ((band 1 1 N).card:ℝ) ≤ (good N).card + ((bad N).card:ℝ) := by
    exact_mod_cast bound hn.le
  have hs := mul_le_mul_of_nonneg_right hb hl.le
  change 3/2 < ((band 1 1 N).card:ℝ)*log N/N at h
  linarith only [cost,hs,(lt_div_iff₀ hp).mp h]
end RichLabels
#print axioms RichLabels.many
end
end

/- WidthGrowth -/
section
/-! A quantitative version of OEIS A111252: count all qualifying primes, not just one per row. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RichLabels
open LabelCount LocalLegendre.Hybrid LocalLegendre.Spectral
set_option maxHeartbeats 1800000

def row (k : ℕ) := (Ioo (k^2) ((k+1)^2)).filter Nat.Prime

def qualifies (p : ℕ) : Prop := p.Prime ∧
  ∃ k : ℕ, k^2 < p ∧ p < (k+1)^2 ∧ ((k+1)^2 - k^2).Prime

def hits (X : ℕ) := (range (X+1)).filter qualifies

lemma supply {N q : ℕ} (hn : 2 ≤ N) (hq : q ∈ good N) :
    (N:ℝ) ≤ ((row (q/2)).card:ℝ) * 8 * log N := by
  obtain ⟨hb,ha⟩ := mem_filter.mp hq
  obtain ⟨_,_,hk,_,_⟩ := index (by omega) hb
  let i := q/2-N
  have hi : N+i = q/2 := by omega
  have np : (1:ℝ) < N := by exact_mod_cast hn
  have lp := log_pos np
  have d : 2*(N:ℝ) ≤ edge N (i+1)-edge N i := by
    unfold edge
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have f : floorLength N (1/27500) ≤ N :=
    div_le_self (by positivity) (Real.one_le_rpow np.le (by norm_num))
  have len : floorLength N (1/27500) ≤ edge N (i+1)-edge N i := by linarith
  obtain ⟨S,v,w⟩ := ha _ _ le_rfl le_rfl len
  have sub : S ⊆ row (q/2) := by
    rw [←hi]
    intro p hp
    obtain ⟨a,b,c⟩ := w p hp
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨?_,?_⟩,a⟩
    · change ((N:ℝ)+i)^2 < (p:ℝ) at b
      exact_mod_cast b
    · change (p:ℝ) < ((N:ℝ)+((i+1:ℕ):ℝ))^2 at c
      rw [Nat.cast_add, Nat.cast_one, ←add_assoc] at c
      exact_mod_cast c
  have g : (S.card:ℝ) ≤ (row (q/2)).card := by exact_mod_cast card_le_card sub
  have v' := (div_le_iff₀ (by positivity : (0:ℝ) < 16*log N)).mp (v.trans g)
  change edge N (i+1)-edge N i ≤ _ at v'
  linarith only [d,v']

lemma ordered {i j p : ℕ} (lt : i < j) (h : p ∈ row i) (g : p ∈ row j) : False := by
  have a := (mem_Ioo.mp (mem_filter.mp h).1).2
  have b := (mem_Ioo.mp (mem_filter.mp g).1).1
  exact (not_lt_of_ge (Nat.pow_le_pow_left lt 2)) (b.trans a)

lemma distinct {N : ℕ} (hn : 2 ≤ N) :
    (good N : Set ℕ).PairwiseDisjoint (fun q => row (q/2)) := by
  intro q h r g ne
  have e := (index (by omega) (mem_filter.mp (show q ∈ good N from h)).1).2.1
  have f := (index (by omega) (mem_filter.mp (show r ∈ good N from g)).1).2.1
  apply Finset.disjoint_left.mpr
  intro p hp gp
  rcases lt_or_gt_of_ne (show q/2 ≠ r/2 by omega) with lt|lt
  · exact ordered lt hp gp
  · exact ordered lt gp hp

lemma contained {N X : ℕ} (hn : 2 ≤ N) (hx : (2*N)^2 ≤ X) :
    (good N).biUnion (fun q => row (q/2)) ⊆ hits X := by
  intro p hp
  obtain ⟨q,hq,h⟩ := mem_biUnion.mp hp
  obtain ⟨pr,e,_,lt,_⟩ := index (by omega) (mem_filter.mp hq).1
  obtain ⟨a,b⟩ := mem_filter.mp h
  obtain ⟨u,v⟩ := mem_Ioo.mp a
  have px := v.trans_le ((Nat.pow_le_pow_left lt 2).trans hx)
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),b,q/2,u,v,?_⟩
  rw [show (q/2+1)^2-(q/2)^2=2*(q/2)+1 from Nat.sub_eq_of_eq_add (by ring),e]
  exact pr

lemma block {N X : ℕ} (hn : 2 ≤ N) (hx : (2*N)^2 ≤ X)
    (count : (N:ℝ) ≤ (good N).card * log N) :
    (N:ℝ)^2 ≤ 8 * ((hits X).card:ℝ) * (log N)^2 := by
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have w := Finset.sum_le_sum (s:=good N) (fun q hq => supply hn hq)
  rw [sum_const,nsmul_eq_mul,←Finset.sum_mul,←Finset.sum_mul,← Nat.cast_sum] at w
  have c : (∑ q ∈ good N,(row (q/2)).card) ≤ (hits X).card := by
    rw [←Finset.card_biUnion (distinct hn)]
    exact card_le_card (contained hn hx)
  have u := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr c)
    (by positivity : 0 ≤ 8 * (log N)^2)
  linarith only [mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_right w hl.le,u]

end RichLabels
#print axioms RichLabels.block
end
end

/- WidthAll -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RichLabels
set_option maxHeartbeats 1800000

/-- A lower bound for the number of terms of A111252 up to any sufficiently large cutoff.
    The statement gives no effective starting value. -/
theorem quantitative : ∀ᶠ X : ℕ in atTop,
    (X:ℝ) / (9 * (log X)^2) ≤ ((hits X).card:ℝ) := by
  obtain ⟨M,hm⟩ := eventually_atTop.mp many
  filter_upwards [eventually_ge_atTop ((2*(M+20))^2)] with X hx
  let N := X.sqrt / 2
  have lo : 2*(M+20) ≤ X.sqrt := Nat.le_sqrt'.mpr hx
  have hn : 20 ≤ N := by omega
  have left : (2*N)^2 ≤ X := Nat.le_sqrt'.mp (by omega)
  have right : X ≤ (2*N+2)^2 := (Nat.lt_succ_sqrt' X).le.trans
    (Nat.pow_le_pow_left (by omega) 2)
  have b := block (by omega : 2 ≤ N) left (hm N (by omega))
  have n : (20:ℝ) ≤ N := by exact_mod_cast hn
  have x : (2*(N:ℝ))^2 ≤ X := by exact_mod_cast left
  have y : (X:ℝ) ≤ (2*(N:ℝ)+2)^2 := by exact_mod_cast right
  have ub : 2*(X:ℝ) ≤ 9*(N:ℝ)^2 := by nlinarith
  have lp := log_pos (show (1:ℝ) < N by linarith)
  have lx := log_le_log (by positivity : (0:ℝ)<(N:ℝ)^2) (show (N:ℝ)^2 ≤ X by nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at lx
  have xp : 0 < log X := by linarith
  have ll : 4*(log N)^2 ≤ (log X)^2 := by nlinarith
  rw [div_le_iff₀ (by positivity : (0:ℝ)<9*(log X)^2)]
  linarith only [b,ub,mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α:=ℝ) (hits X).card)]

end RichLabels
#print axioms RichLabels.quantitative
end
end

/- Nearest -/
section
/-! Distance to a nearest square as in OEIS A047972, for a general natural number p. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Nearest
open RichLabels LabelCount LocalLegendre.Hybrid LocalLegendre.Spectral
set_option maxHeartbeats 1800000

def distance (p : ℕ) := min (p-p.sqrt^2) ((p.sqrt+1)^2-p)
def ratio (p : ℕ) : ℝ := (distance p:ℝ)/√(p:ℝ)

theorem nearest (p : ℕ) :
    (∃ k : ℕ, distance p = Nat.dist p (k^2)) ∧
    ∀ k : ℕ, distance p ≤ Nat.dist p (k^2) := by
  have a : p.sqrt^2 ≤ p := Nat.le_sqrt'.mp le_rfl
  have b : p < (p.sqrt+1)^2 := Nat.lt_succ_sqrt' p
  unfold distance Nat.dist
  constructor
  · by_cases h : p-p.sqrt^2 ≤ (p.sqrt+1)^2-p
    · exact ⟨p.sqrt, by omega⟩
    · exact ⟨p.sqrt+1, by omega⟩
  intro k
  rcases le_or_gt k p.sqrt with u|u
  · have := Nat.pow_le_pow_left u 2
    omega
  · have : (p.sqrt+1)^2 ≤ k^2 := Nat.pow_le_pow_left u 2
    omega

theorem bound {p : ℕ} (hp : 0 < p) : (distance p:ℝ) < √(p:ℝ) := by
  have a : p.sqrt^2 ≤ p := Nat.le_sqrt'.mp le_rfl
  rcases a.eq_or_lt with h|h
  · have z : distance p = 0 := by unfold distance; omega
    rw [z,Nat.cast_zero]
    positivity
  have b : distance p ≤ p.sqrt := by
    have : (p.sqrt+1)^2 = p.sqrt^2+2*p.sqrt+1 := by ring
    unfold distance
    omega
  exact (Nat.cast_le.mpr b).trans_lt (Real.lt_sqrt_of_sq_lt (by exact_mod_cast h))

theorem unit_interval {p : ℕ} (hp : 0 < p) : ratio p ∈ Set.Ico (0:ℝ) 1 :=
  ⟨by unfold ratio; positivity, (div_lt_one (by positivity : 0 < √(p:ℝ))).mpr (bound hp)⟩

lemma estimate {p k : ℕ} {t d : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 < d) (hd' : d ≤ 1/2) (big : 1 ≤ d*(k:ℝ))
    (l : (k:ℝ)^2+t*k < p) (u : (p:ℝ) < (k:ℝ)^2+(t+d)*k) :
    k^2 < p ∧ p < (k+1)^2 ∧ |ratio p - t| < 3*d := by
  obtain ⟨h0,h1⟩ := ht
  have kn := Nat.cast_nonneg (α:=ℝ) k
  have left : (k:ℝ)^2 < p := by linarith only [l,mul_nonneg h0 kn]
  have right : (p:ℝ) < ((k:ℝ)+1)^2 := by
    linarith only [u,mul_le_mul_of_nonneg_right (show t+d ≤ 2 by linarith) kn]
  have a : k^2 < p := by exact_mod_cast left
  have b : p < (k+1)^2 := by exact_mod_cast right
  have eq : p.sqrt = k := by
    have := Nat.le_sqrt'.mpr a.le
    have := lt_of_not_ge (mt (Nat.le_sqrt' (m:=k+1) (n:=p)).mp (not_le.mpr b))
    omega
  have expr : (distance p:ℝ) = min ((p:ℝ)-(k:ℝ)^2) (((k:ℝ)+1)^2-p) := by
    rw [distance,eq,Nat.cast_min,Nat.cast_sub a.le,Nat.cast_sub b.le]
    push_cast
    rfl
  have sl := Real.lt_sqrt_of_sq_lt left
  have su := (Real.sqrt_lt' (by positivity)).mpr right
  have sp := kn.trans_lt sl
  have v := mul_le_mul_of_nonneg_right h1 kn
  have dd := mul_lt_mul_of_pos_left sl hd
  have tt := mul_le_mul_of_nonneg_left su.le h0
  have tt' := mul_le_mul_of_nonneg_left sl.le h0
  refine ⟨a,b,?_⟩
  rw [ratio,expr,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ sp,lt_min_iff]
    constructor <;> linarith only [l,u,hd,dd,big,tt,h1,v]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ sp]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [u,dd,big,tt'])

end Nearest
#print axioms Nearest.nearest
#print axioms Nearest.bound
#print axioms Nearest.estimate
end
end

/- PrimeClusters -/
section
/-!
Every sufficiently large block contains many prime-width rows.
On each such row the normalized distance visits every prescribed neighbourhood
of every point of [0,1]. The same set of rows works for every center.
-/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Nearest
open RichLabels LabelCount LocalLegendre.Hybrid LocalLegendre.Spectral
set_option maxHeartbeats 1800000

def near (k : ℕ) (t ε : ℝ) := (RichLabels.row k).filter fun p => |ratio p-t| < ε

theorem simultaneous {d : ℝ} (hd : 0 < d) (hs : d ≤ 1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ q ∈ good N, ∀ t ∈ Set.Icc (0:ℝ) 1,
      d*N/(16*log N) ≤ ((near (q/2) t (3*d)).card:ℝ) := by
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/27500/2)).comp gn
  filter_upwards [grow.eventually_ge_atTop (1/d),gn.eventually_ge_atTop (1/d),
    eventually_gt_atTop (1:ℕ)] with N pw lo hn
  intro q hq t ht
  obtain ⟨hb,ha⟩ := mem_filter.mp hq
  obtain ⟨_,_,hk,_,_⟩ := index hn.le hb
  let k := q/2
  let i := k-N
  have eq : N+i = k := by unfold i k;omega
  have kn : (N:ℝ) ≤ k := Nat.cast_le.mpr hk
  have kp := Nat.cast_nonneg (α:=ℝ) k
  have lp := log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have big : 1 ≤ d*(k:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (le_trans lo kn)
  have len : floorLength N (1/27500) ≤ d*N := by
    change 1/d ≤ (N:ℝ)^(1/27500/2:ℝ) at pw
    have z := (div_le_iff₀ hd).mp pw
    rw [floorLength,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) N)]
  let x := (k:ℝ)^2+t*k
  let y := (k:ℝ)^2+(t+d)*k
  have left : edge N i ≤ x := by
    rw [edge,← Nat.cast_add,eq]
    exact le_add_of_nonneg_right (mul_nonneg ht.1 kp)
  have right : y ≤ edge N (i+1) := by
    rw [edge,Nat.cast_add,Nat.cast_one,←add_assoc,←Nat.cast_add,eq]
    unfold y
    linarith only [mul_le_mul_of_nonneg_right (show t+d ≤ 2 by linarith [ht.2]) kp]
  have diff : d*(N:ℝ) ≤ y-x := by
    unfold x y
    linarith only [mul_le_mul_of_nonneg_left kn hd.le]
  obtain ⟨S,v,w⟩ := ha x y left right (len.trans diff)
  have sub : S ⊆ near k t (3*d) := by
    intro p hp
    obtain ⟨pp,a,b⟩ := w p hp
    obtain ⟨l,u,c⟩ := estimate ht hd hs big a b
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨l,u⟩,pp⟩,c⟩
  exact (div_le_div_of_nonneg_right diff (by positivity)).trans
    (v.trans (Nat.cast_le.mpr (card_le_card sub)))

/-- Arbitrarily large witnesses are available even among the primes in A111252. -/
theorem witnesses {t ε : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε) (B : ℕ) :
    ∃ p > B, qualifies p ∧ |ratio p - t| < ε := by
  let d := min (ε/4) (1/2)
  have hd : 0 < d := by unfold d; positivity
  have des : 3*d < ε := by linarith only [he,show d ≤ ε/4 from min_le_left _ _]
  obtain ⟨N,⟨a,b⟩,hn⟩ := ((many.and (simultaneous hd (min_le_right _ _))).and
    (eventually_gt_atTop (B+1))).exists
  have np : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have lp := log_pos np
  have nonempty : 0 < (good N).card := by
    by_contra! e
    rw [show (good N).card = 0 by omega,Nat.cast_zero,zero_mul] at a
    linarith
  obtain ⟨q,hq⟩ := card_pos.mp nonempty
  have count := b q hq t ht
  have pos : 0 < ((near (q/2) t (3*d)).card:ℝ) := lt_of_lt_of_le (by positivity) count
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (near (q/2) t (3*d)).card by exact_mod_cast pos)
  have mem : p ∈ (good N).biUnion (fun j => RichLabels.row (j/2)) :=
    mem_biUnion.mpr ⟨q,hq,(mem_filter.mp hp).1⟩
  have goodp := (mem_filter.mp (contained (by omega : 2 ≤ N) le_rfl mem)).2
  have kn := (index (by omega) (mem_filter.mp hq).1).2.2.1
  have l := (mem_Ioo.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  exact ⟨p,by nlinarith,goodp,((mem_filter.mp hp).2.trans des)⟩

end Nearest
#print axioms Nearest.simultaneous
#print axioms Nearest.witnesses
end
end

/- A047972 -/
section
/-! Ya-Ping Lu's 2021 OEIS A047972 comment, including the suggested limsup interpretation.
The literal limit was already refuted in https://github.com/lefttosolve2/open-math-agents/pull/65549 .
We show the entire accumulation set, including with a prime-width restriction (A111252).
Indexing is zero-based: the first prime here is Nat.nth Nat.Prime 0 = 2.
-/
open Filter Real
open scoped Classical Topology
noncomputable section
namespace Nearest
open RichLabels
set_option maxHeartbeats 1200000

def value (n : ℕ) := ratio (Nat.nth Nat.Prime n)

theorem below (n : ℕ) : value n ∈ Set.Ico (0:ℝ) 1 :=
  unit_interval (Nat.prime_nth_prime n).pos

def accumulates (P : ℕ → Prop) (t : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ B : ℕ, ∃ n > B, P (Nat.nth Nat.Prime n) ∧ |value n-t| < ε

lemma necessary {P : ℕ → Prop} {t : ℝ} (h : accumulates P t) : t ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · by_contra! a
    obtain ⟨n,_,_,b⟩ := h (-t) (by linarith) 0
    linarith [(abs_lt.mp b).2,(below n).1]
  · by_contra! a
    obtain ⟨n,_,_,b⟩ := h (t-1) (by linarith) 0
    linarith [(abs_lt.mp b).1,(below n).2]

theorem restricted (t : ℝ) : accumulates qualifies t ↔ t ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨necessary,?_⟩
  intro ht ε he B
  obtain ⟨p,b,g,a⟩ := witnesses ht he (Nat.nth Nat.Prime B)
  have nth := Nat.nth_count g.1
  refine ⟨Nat.count Nat.Prime p,?_,by rw [nth]; exact g,by rw [value,nth]; exact a⟩
  by_contra! le
  have u := Nat.nth_monotone Nat.infinite_setOfPred_prime le
  rw [nth] at u
  exact (not_lt_of_ge u) b

theorem all_primes (t : ℝ) : accumulates (fun _ => True) t ↔ t ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨necessary,?_⟩
  intro ht ε he B
  obtain ⟨n,b,_,g⟩ := (restricted t).mpr ht ε he B
  exact ⟨n,b,trivial,g⟩

theorem upper_limit : limsup value atTop = 1 := by
  have s : {a : ℝ | ∀ᶠ n : ℕ in atTop, value n ≤ a} = Set.Ici 1 := by
    ext a
    change (∀ᶠ n : ℕ in atTop, value n ≤ a) ↔ 1 ≤ a
    refine ⟨fun h => ?_,fun h => Eventually.of_forall (fun n => (below n).2.le.trans h)⟩
    obtain ⟨B,b⟩ := eventually_atTop.mp h
    by_contra! l
    obtain ⟨n,g,_,u⟩ := (restricted 1).mpr (by simp) (1-a) (by linarith) B
    linarith [(abs_lt.mp u).1,b n g.le]
  rw [limsup_eq,s,csInf_Ici]

theorem lower_limit : liminf value atTop = 0 := by
  have s : {a : ℝ | ∀ᶠ n : ℕ in atTop, a ≤ value n} = Set.Iic 0 := by
    ext a
    change (∀ᶠ n : ℕ in atTop, a ≤ value n) ↔ a ≤ 0
    refine ⟨fun h => ?_,fun h => Eventually.of_forall (fun n => h.trans (below n).1)⟩
    obtain ⟨B,b⟩ := eventually_atTop.mp h
    by_contra! l
    obtain ⟨n,g,_,u⟩ := (restricted 0).mpr (by simp) a l B
    linarith [(abs_lt.mp u).2,b n g.le]
  rw [liminf_eq,s,csSup_Iic]

theorem no_limit (c : ℝ) : ¬ Tendsto value atTop (𝓝 c) := by
  intro h
  have a := h.limsup_eq
  have b := h.liminf_eq
  rw [upper_limit] at a
  rw [lower_limit] at b
  linarith
end Nearest
#print axioms Nearest.restricted
#print axioms Nearest.all_primes
#print axioms Nearest.upper_limit
#print axioms Nearest.lower_limit
#print axioms Nearest.no_limit
end
end

/- WindowCount -/
section
/-!
Simultaneous counting extension of A047972 and A111252.
No effective threshold or asymptotic equivalence is claimed.
-/
open Filter Finset Real
open scoped Classical Topology
noncomputable section
namespace Nearest
open RichLabels
set_option maxHeartbeats 1500000

def closeHits (X : ℕ) (t ε : ℝ) := (hits X).filter fun p => |ratio p-t| < ε

lemma count_block {N X : ℕ} (hn : 2 ≤ N) (hx : (2*N)^2 ≤ X)
    (count : (N:ℝ) ≤ (good N).card * log N) {d t : ℝ} (hd : 0 < d)
    (rich : ∀ q ∈ good N, d*N/(16*log N) ≤ ((near (q/2) t (3*d)).card:ℝ)) :
    d*(N:ℝ)^2 ≤ 16 * ((closeHits X t (3*d)).card:ℝ) * (log N)^2 := by
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have ds : (good N : Set ℕ).PairwiseDisjoint (fun q => near (q/2) t (3*d)) := by
    intro q h r g ne
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (distinct hn h g ne)
  have sub : (good N).biUnion (fun q => near (q/2) t (3*d)) ⊆ closeHits X t (3*d) := by
    intro p hp
    obtain ⟨q,hq,s⟩ := mem_biUnion.mp hp
    have mem : p ∈ (good N).biUnion (fun j => row (j/2)) :=
      mem_biUnion.mpr ⟨q,hq,(mem_filter.mp s).1⟩
    exact mem_filter.mpr ⟨contained hn hx mem,(mem_filter.mp s).2⟩
  have c : (∑ q ∈ good N,(near (q/2) t (3*d)).card) ≤ (closeHits X t (3*d)).card := by
    rw [←Finset.card_biUnion ds]
    exact card_le_card sub
  have w := Finset.sum_le_sum (s:=good N) (fun q hq => rich q hq)
  rw [sum_const,nsmul_eq_mul,←Nat.cast_sum,←mul_div_assoc] at w
  have b := (div_le_iff₀ (by positivity : (0:ℝ) < 16*log N)).mp (w.trans (Nat.cast_le.mpr c))
  linarith only [mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ d*(N:ℝ)),
    mul_le_mul_of_nonneg_right b hl.le]

/-- For any fixed radius up to one, the threshold works for every center simultaneously. -/
theorem uniform_count {ε : ℝ} (he : 0 < ε) (hes : ε ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ε*X/(54*(log X)^2) ≤ ((closeHits X t ε).card:ℝ) := by
  have hd : 0 < ε/3 := by positivity
  obtain ⟨M,hm⟩ := eventually_atTop.mp (many.and (simultaneous hd (by linarith)))
  filter_upwards [eventually_ge_atTop ((2*(M+20))^2)] with X hx
  intro t ht
  let N := X.sqrt / 2
  have lo : 2*(M+20) ≤ X.sqrt := Nat.le_sqrt'.mpr hx
  have hn : 20 ≤ N := by omega
  have left : (2*N)^2 ≤ X := Nat.le_sqrt'.mp (by omega)
  have right : X ≤ (2*N+2)^2 := (Nat.lt_succ_sqrt' X).le.trans
    (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨c,s⟩ := hm N (by omega)
  have b := count_block (by omega : 2 ≤ N) left c hd (fun q hq => s q hq t ht)
  rw [show 3 * (ε/3) = ε by ring] at b
  have n : (20:ℝ) ≤ N := by exact_mod_cast hn
  have x : (2*(N:ℝ))^2 ≤ X := by exact_mod_cast left
  have y : (X:ℝ) ≤ (2*(N:ℝ)+2)^2 := by exact_mod_cast right
  have ub : 2*(X:ℝ) ≤ 9*(N:ℝ)^2 := by nlinarith
  have lp := log_pos (show (1:ℝ) < N by linarith)
  have lx := log_le_log (by positivity : (0:ℝ)<(N:ℝ)^2) (show (N:ℝ)^2 ≤ X by nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at lx
  have xp : 0 < log X := by linarith
  have ll : 4*(log N)^2 ≤ (log X)^2 := by nlinarith
  rw [div_le_iff₀ (by positivity : (0:ℝ)<54*(log X)^2)]
  linarith only [b,mul_le_mul_of_nonneg_left ub he.le,
    mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α:=ℝ) (closeHits X t ε).card)]
end Nearest
#print axioms Nearest.uniform_count
end
end

/- HilliardMonotone -/
section
/-!
C. Hilliard, OEIS A089610 (2003), second conjecture in the comments.
https://oeis.org/A089610

The strict increase conjecture has already been refuted. See
https://www.trureturing.org/research/oeis-a089610-square-interval-prime-count-eventual-increase-refutation/
and https://lefttosolve.com/p/oeis-a089610 .
Here we group candidates in blocks of three to bound the wait until a
non-increase. The conjecture on positivity after 17 is separate.
-/

namespace HilliardMonotone
open Finset

/-- Count the primes in the interval specified by A089610. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Ioc (n^2) ⌊((n : ℝ) + 1/2)^2⌋₊).filter Nat.Prime).card

lemma upper_endpoint (n : ℕ) : ⌊((n : ℝ) + 1/2)^2⌋₊ = n^2+n := by
  rw [Nat.floor_eq_iff (by positivity)]
  push_cast
  constructor <;> nlinarith

theorem pi_difference (n : ℕ) :
    a n = Nat.primeCounting (n^2+n) - Nat.primeCounting (n^2) := by
  unfold a
  rw [upper_endpoint]
  have he : (Ioc (n^2) (n^2+n)).filter Nat.Prime =
      Nat.primesLE (n^2+n) \ Nat.primesLE (n^2) := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  rw [he, card_sdiff_of_subset (Nat.primesLE_mono (Nat.le_add_right _ _)),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

/-- Every block (3j,3j+3] above 3 contains at most one prime. -/
theorem triple_bound (m : ℕ) (hm : 0 < m) : a (3*m) ≤ m := by
  let b := (3*m)^2
  have hb : 3 < b := by unfold b; nlinarith
  have divb : 3 ∣ b := by exact ⟨3*m^2, by unfold b; ring⟩
  let S := (Ioc b (b+3*m)).filter Nat.Prime
  have spec (p : ℕ) (h : p ∈ S) :
      b < p ∧ p ≤ b+3*m ∧ p%2=1 ∧ ¬3 ∣ p := by
    obtain ⟨hI, hp⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hI
    refine ⟨lo,hi,by have := hp.eq_two_or_odd; omega,?_⟩
    intro h3
    have := hp.eq_one_or_self_of_dvd 3 h3
    omega
  unfold a
  rw [upper_endpoint]
  change S.card ≤ m
  conv_rhs => rw [← card_range m]
  apply card_le_card_of_injOn (fun p => p/3-b/3)
  · intro p hp
    obtain ⟨_,_,_,_⟩ := spec p hp
    change p/3-b/3 ∈ range m
    apply mem_range.mpr
    omega
  · intro p hp q hq he
    obtain ⟨_,_,_,_⟩ := spec p hp
    obtain ⟨_,_,_,_⟩ := spec q hq
    change p/3-b/3 = q/3-b/3 at he
    have h : p / 3 = q / 3 := by omega
    have h1 : p < q+2 := by omega
    have h2 : q < p+2 := by omega
    omega

/-- A non-increase occurs before 3(floor(N/2)+1). -/
theorem window (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n < 3*(N/2+1) ∧ a (n+1) ≤ a n := by
  by_contra! h
  let m := N/2 + 1
  have grow : ∀ t : ℕ, t ≤ 3*m-N → a N + t ≤ a (N+t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have g := h (N+t) (by omega) (by unfold m at ht; omega)
      rw [← Nat.add_assoc N t 1]
      have := ih (by omega)
      omega
  have le : N ≤ 3*m := by unfold m; omega
  have u := grow (3*m-N) le_rfl
  rw [Nat.add_sub_of_le le] at u
  have cap := triple_bound m (by unfold m; omega)
  unfold m at *
  omega

theorem infinitely_many : {n : ℕ | a (n+1) ≤ a n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, _, v⟩ := window (N+1)
  exact ⟨n, v, hn⟩

theorem refutation : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n < a (n+1) := by
  rintro ⟨N,h⟩
  obtain ⟨n,hn,_,v⟩ := window N
  exact (h n hn).not_ge v

#print axioms upper_endpoint
#print axioms pi_difference
#print axioms triple_bound
#print axioms window
#print axioms infinitely_many
#print axioms refutation
end HilliardMonotone
end

/- HilliardWindows -/
section
/-!
A short interval with a non-increase of A089610, using the exceptional
set estimate from the local square-interval project. For every fixed
natural k, all sufficiently large N have a non-increase at distance
strictly less than N / (log N)^(k+1). The threshold may depend on k.
-/

namespace HilliardMonotone
open Finset Filter Real
open LocalLegendre.Hybrid LocalLegendre.Spectral
open AnalyticNumberTheory.PrimeDistribution
noncomputable section

private def mass (m : ℕ) : ℝ :=
  Chebyshev.theta ((m:ℝ)^2 + m) - Chebyshev.theta ((m:ℝ)^2)

private lemma compare (m : ℕ) (hm : 0 < m) :
    a m * log ((m:ℝ)^2) ≤ mass m ∧ mass m ≤ a m * log ((m:ℝ)^2 + m) := by
  have c : (a m : ℝ) = primePi ((m:ℝ)^2 + m) - primePi ((m:ℝ)^2) := by
    rw [pi_difference, Nat.cast_sub (Nat.monotone_primeCounting (Nat.le_add_right _ _)),
      ←primePi_natCast, ←primePi_natCast]
    push_cast
    rfl
  rw [c]
  exact theta_interval_primePi_comparison (by positivity) (by linarith [(Nat.cast_nonneg (α:=ℝ) m)])

private lemma gap {N i j : ℕ} (n1 : 1 < (N:ℝ)) (lt : i < j)
    (g : a (N+i) + j ≤ a (N+j) + i) :
    ((j:ℝ)-i) * log N ≤ mass (N+j) - mass (N+i) := by
  have ip : 0 < N+i := by exact Nat.add_pos_left (Nat.cast_pos.mp (zero_lt_one.trans n1)) i
  have jp : 0 < N+j := by omega
  have e : ((N+i:ℕ):ℝ)+1 ≤ ((N+j:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_left lt N
  have b : ((N+i:ℕ):ℝ)^2 + (N+i:ℕ) ≤ ((N+j:ℕ):ℝ)^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) (N+i)]
  have d : (N:ℝ) ≤ ((N+j:ℕ):ℝ)^2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  have sub : (j:ℝ)-i ≤ (a (N+j):ℝ)-a (N+i) := by
    have h : (a (N+i):ℝ) + j ≤ (a (N+j):ℝ) + i := by exact_mod_cast g
    linarith
  have w := mul_le_mul sub (log_le_log (by linarith : (0:ℝ)<N) d)
    (log_nonneg n1.le) (le_trans (sub_nonneg.mpr (Nat.cast_le.mpr lt.le)) sub)
  have lo := (compare _ jp).1
  have hi := (compare _ ip).2.trans (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) b) (Nat.cast_nonneg _))
  linarith only [lo,hi,w]

private lemma good_rows (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ bad : Finset ℕ,
      (bad.card:ℝ) ≤ (N:ℝ)^(79/100:ℝ) ∧
      ∀ i < N, i ∉ bad →
        (log N)^k * |mass (N+i) - ((N:ℝ)+i)| ≤ 7*N := by
  filter_upwards [local_bounds (e:=1/27500) (by norm_num) (by norm_num) k,
    few_expensive (e:=1/27500) (by norm_num) (by norm_num) k,
    eventually_gt_atTop (1:ℕ)] with N h c hn
  rw [show loss (1/27500) = 79/100 by unfold loss; norm_num] at c
  refine ⟨_, c, ?_⟩
  intro i hi ok
  have e : edge N i + ((N:ℝ)+i) ≤ edge N (i+1) := by
    unfold edge
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) N]
  have u := h i hi ok (edge N i) _ le_rfl (le_add_of_nonneg_right (by positivity)) e
  have f : floorLength N (1/27500) ≤ N := by
    apply div_le_self (Nat.cast_nonneg _)
    exact one_le_rpow (by exact_mod_cast hn.le) (by norm_num)
  rw [discrepancy,add_sub_cancel_left] at u
  unfold mass
  push_cast
  unfold edge at u
  linarith only [u,f,Nat.cast_lt (α:=ℝ) |>.mpr hi]

/-- Select two well separated good rows from the same short window. -/
private lemma two_rows {N : ℕ} {L : ℝ} (n1 : 1 < (N:ℝ)) (l : 1 < L)
    (small : L ≤ (1/16:ℝ)*(N:ℝ)^(21/100:ℝ)) (bad : Finset ℕ)
    (b : (bad.card:ℝ) ≤ (N:ℝ)^(79/100:ℝ)) :
    ∃ i j : ℕ, i < j ∧ j < N ∧ (j:ℝ)*L ≤ N ∧ i ∉ bad ∧ j ∉ bad ∧
      (N:ℝ) < 2 * L * ((j:ℝ)-i) := by
  have np := zero_lt_one.trans n1
  have lp := zero_lt_one.trans l
  have c : ((bad.card:ℝ)+1)*L ≤ (N:ℝ)/8 := by
    have a := one_le_rpow n1.le (by norm_num : (0:ℝ)≤79/100)
    have v := mul_le_mul (show (bad.card:ℝ)+1 ≤ 2*(N:ℝ)^(79/100:ℝ) by linarith)
      small lp.le (by positivity)
    rw [show 2*(N:ℝ)^(79/100:ℝ)*(1/16*N^(21/100:ℝ)) =
          (1/8)*((N:ℝ)^(79/100:ℝ)*(N:ℝ)^(21/100:ℝ)) by ring,
        ← rpow_add np, show (79/100:ℝ)+21/100=1 by norm_num, rpow_one] at v
    linarith
  let s := ⌊(N:ℝ)/L⌋₊
  have u : (s:ℝ)*L ≤ N := (le_div_iff₀ lp).mp (Nat.floor_le (by positivity))
  have v : (N:ℝ) < ((s:ℝ)+1)*L := (div_lt_iff₀ lp).mp (Nat.lt_floor_add_one _)
  have hs : s < N := Nat.cast_lt (α:=ℝ) |>.mp
    ((le_div_iff₀ lp).mpr u |>.trans_lt (div_lt_self np l))
  have bl : 2*bad.card < s := by
    have w : (2:ℝ)*bad.card < s := (mul_lt_mul_iff_left₀ lp).mp (by linarith)
    exact_mod_cast w
  obtain ⟨i,i1,i2⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < (Icc 0 bad.card).card by rw [Nat.card_Icc]; omega)
  obtain ⟨j,j1,j2⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < (Icc (s-bad.card) s).card by rw [Nat.card_Icc]; omega)
  obtain ⟨_,ci⟩ := mem_Icc.mp i1
  obtain ⟨dj,cj⟩ := mem_Icc.mp j1
  have gi := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr ci) lp.le
  have gj : (s:ℝ) ≤ (j:ℝ)+bad.card := by exact_mod_cast (show s≤j+bad.card by omega)
  refine ⟨i,j,by omega,by omega,?_,i2,j2,?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cj) lp.le).trans u
  · linarith only [gi,mul_le_mul_of_nonneg_right gj lp.le,v,c,np,lp]

/-- No long stretch of consecutive strict increases can persist at this scale. -/
theorem log_window (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, N ≤ n ∧
      ((n:ℝ)-N) * (log N)^(k+1) < N ∧ a (n+1) ≤ a n := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have b := (isLittleO_log_rpow_rpow_atTop ((k+1:ℕ):ℝ)
    (by norm_num : (0:ℝ)<21/100)).bound (by norm_num : (0:ℝ)<1/16)
  filter_upwards [good_rows (k+1), t.eventually b, t.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp t).eventually_ge_atTop 32] with N h small n1 big
  change 1 < (N:ℝ) at n1
  change 32 ≤ log N at big
  have np := zero_lt_one.trans n1
  have lp := log_pos n1
  let L := (log N)^(k+1)
  have l : 1 < L := one_lt_pow₀ (by linarith) (by omega)
  simp only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg lp.le _),
    Real.norm_of_nonneg (rpow_nonneg np.le _)] at small
  obtain ⟨bad,card,good⟩ := h
  obtain ⟨i,j,ij,jN,jL,gi,gj,sep⟩ := two_rows n1 l small bad card
  by_contra! no
  have grow (r : ℕ) (ri : i ≤ r) (rj : r ≤ j) :
      a (N+i)+r ≤ a (N+r)+i := by
    induction r, ri using Nat.le_induction with
    | base => exact le_rfl
    | succ r _ ih =>
      have rv := no (N+r) (by omega)
      have rr : ((↑(N+r):ℝ)-N)*L < N := by
        rw [Nat.cast_add,add_sub_cancel_left]
        exact (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr rj) (zero_lt_one.trans l)).trans_le jL
      have w := rv rr
      have := ih (by omega)
      rw [← Nat.add_assoc N r 1]
      omega
  have delta := gap n1 ij (grow j ij.le le_rfl)
  have left := (mul_le_mul_of_nonneg_left (neg_le_abs _) (zero_lt_one.trans l).le).trans
    (good i (ij.trans jN) gi)
  have right := (mul_le_mul_of_nonneg_left (le_abs_self _) (zero_lt_one.trans l).le).trans
    (good j jN gj)
  have gg := mul_le_mul_of_nonneg_left delta (zero_lt_one.trans l).le
  have scale := mul_le_mul_of_nonneg_left big
    (mul_nonneg (zero_lt_one.trans l).le (sub_nonneg.mpr (Nat.cast_le.mpr ij.le)))
  change L * _ ≤ _ at left right
  linarith only [gg,scale,left,right,sep,np]

#print axioms log_window
end
end HilliardMonotone
end

/- HalfRows -/
section
/-! Dyadic exceptional sets for the A069160 window and both halves of
a square interval. All bounds are "almost all", with no assertion that
the exceptional set is empty. -/

noncomputable section
namespace HalfRows
open Real Filter Finset LocalLegendre.Hybrid LocalLegendre.Spectral
open scoped Classical
open AnalyticNumberTheory.PrimeDistribution

set_option maxHeartbeats 800000

/-- Strict inequality at both ends. The moving width counts primes strictly below n. -/
def a069160 (n : ℕ) : ℕ :=
  ((Ioo (n^2) (n^2+n.primeCounting')).filter Nat.Prime).card

private def width (n : ℕ) := n.primeCounting' - 1

private def hits (a b : ℕ) := ((Ioc a b).filter Nat.Prime).card

private lemma card_hits {a b : ℕ} (ab : a ≤ b) :
    (hits a b : ℝ) = primePi (b:ℝ) - primePi (a:ℝ) := by
  have he : (Ioc a b).filter Nat.Prime = b.primesLE \ a.primesLE := by
    ext p
    rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  rw [hits, he, card_sdiff_of_subset (Nat.primesLE_mono ab),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
    Nat.cast_sub (Nat.monotone_primeCounting ab), primePi_natCast, primePi_natCast]

private lemma strict_hits (n : ℕ) : a069160 n = hits (n^2) (n^2 + width n) := by
  unfold a069160 hits
  congr 2
  ext p
  rw [mem_Ioo, mem_Ioc]
  unfold width
  omega

private lemma width_pnt (δ : ℝ) (d : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, |(width n:ℝ)*log n - n| ≤ δ*n := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have p := Metric.tendsto_nhds.mp (tendsto_primePi_mul_log_div_atTop.comp t)
    (δ/2) (by positivity)
  have u := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1)).bound
    (by positivity : 0<δ/4)
  filter_upwards [p, t.eventually u, t.eventually_gt_atTop 1] with n h small h1
  change 1 < (n:ℝ) at h1
  have np := zero_lt_one.trans h1
  have lp := log_pos h1
  change dist (primePi (n:ℝ) * log n / n) 1 < δ / 2 at h
  rw [Real.dist_eq,primePi_natCast,abs_lt] at h
  have h₁ := (lt_div_iff₀ np).mp (show 1-δ/2 < n.primeCounting*log n/n by linarith)
  have h₂ := (div_lt_iff₀ np).mp (show n.primeCounting*log n/n < 1+δ/2 by linarith)
  simp only [Real.rpow_one,Real.norm_of_nonneg np.le, Real.norm_of_nonneg lp.le] at small
  have w : width n ≤ n.primeCounting ∧ n.primeCounting ≤ width n + 2 := by
    unfold width Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ]
    split <;> omega
  have wl := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr w.1) lp.le
  have wr := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr w.2) lp.le
  push_cast at wr
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,wl,wr,small,lp]

private lemma approximate {N n a b : ℕ}
    (big : 5 ≤ log N) (np : 1 < (N:ℝ)) (lo : N ≤ n)
    (ha : n^2 ≤ a) (ab : a ≤ b) (hb : b ≤ (n+1)^2)
    (error : log N * discrepancy a b ≤ 5*((b:ℝ)-a)) :
    log N * |(hits a b:ℝ) * (2*log n) - ((b:ℝ)-a)| ≤ 7*((b:ℝ)-a) := by
  have hln := log_le_log (zero_lt_one.trans np) (Nat.cast_le.mpr lo)
  have n1 : 1 < (n:ℝ) := np.trans_le (Nat.cast_le.mpr lo)
  have n0 := zero_lt_one.trans n1
  have ap : 0 < (a:ℝ) := (by positivity : 0 < (n:ℝ)^2).trans_le (by exact_mod_cast ha)
  have ab' : (a:ℝ) ≤ b := Nat.cast_le.mpr ab
  have al : 2 * log n ≤ log a := by
    have m := Real.log_le_log (by positivity : 0 < (n:ℝ)^2)
      (show (n:ℝ)^2 ≤ a by exact_mod_cast ha)
    rw [Real.log_pow] at m
    simpa using m
  have bl : log b ≤ 2 * log n + 2 := by
    have m := Real.log_le_log (ap.trans_le ab')
      (show (b:ℝ) ≤ ((n:ℝ)+1)^2 by exact_mod_cast hb)
    have w := Real.log_le_log (by positivity : 0 < (n:ℝ)+1)
      (show (n:ℝ)+1 ≤ 2*n by linarith)
    rw [Real.log_mul (by norm_num) n0.ne'] at w
    rw [Real.log_pow] at m
    push_cast at m
    linarith [Real.log_two_lt_d9]
  have c := theta_interval_primePi_comparison ap ab'
  rw [← card_hits ab] at c
  have non := Nat.cast_nonneg (α:=ℝ) (hits a b)
  have low := (mul_le_mul_of_nonneg_left al non).trans c.1
  have high := c.2.trans (mul_le_mul_of_nonneg_left bl non)
  have lp := log_pos np
  unfold discrepancy at error
  have em := (mul_le_mul_of_nonneg_left (neg_le_abs _) lp.le).trans error
  have ep := (mul_le_mul_of_nonneg_left (le_abs_self _) lp.le).trans error
  have mid := (mul_le_mul_of_nonneg_right big (abs_nonneg _)).trans error
  have cap : (hits a b:ℝ)*log N ≤ (b:ℝ)-a := by
    linarith only [low,mid,le_abs_self (Chebyshev.theta b-Chebyshev.theta a-((b:ℝ)-a)),
      mul_le_mul_of_nonneg_left hln non]
  rw [←abs_of_pos lp,← abs_mul,abs_le]
  constructor <;> linarith only [em,ep,cap,mul_le_mul_of_nonneg_left low lp.le,
    mul_le_mul_of_nonneg_left high lp.le, ab']

private def reliable (N n : ℕ) :=
  ∀ a b : ℕ, n^2 ≤ a → a ≤ b → b ≤ (n+1)^2 →
    floorLength N (1/27500) ≤ (b:ℝ) - a →
      log N * |(hits a b:ℝ) * (2*log n) - ((b:ℝ)-a)| ≤ 7*((b:ℝ)-a)

private lemma exceptional :
    ∀ᶠ N : ℕ in atTop,
      (((range N).filter fun i => ¬reliable N (N+i)).card:ℝ) ≤ (N:ℝ)^(79/100:ℝ) := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [local_bounds (e:=1/27500) (by norm_num) (by norm_num) 1,
    few_expensive (e:=1/27500) (by norm_num) (by norm_num) 1, t.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp t).eventually_ge_atTop 5] with N h c np big
  rw [show loss (1/27500)=79/100 by unfold loss; norm_num] at c
  apply le_trans _ c
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨m,bad⟩ := mem_filter.mp hi
  by_contra ok
  apply bad
  intro a b ha ab hb l
  apply approximate big np (Nat.le_add_right _ _) ha ab hb
  have u := h i (mem_range.mp m) ok a b (by unfold edge; exact_mod_cast ha)
    (by exact_mod_cast ab) (by unfold edge; rw [Nat.add_assoc] at hb; exact_mod_cast hb)
  rw [pow_one] at u
  linarith only [u,l]

private lemma width_approx (δ : ℝ) (d : 0 < δ) (d' : δ ≤ 1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ i < N, reliable N (N+i) →
      |(a069160 (N+i) : ℝ) * (2*(log (N+i:ℕ))^2) - (N+i:ℕ)| ≤ 3*δ*(N+i:ℕ) := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have u := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1/27500/2)).bound
    (by norm_num : (0:ℝ)<1/4)
  obtain ⟨M,m⟩ := eventually_atTop.mp (width_pnt δ d)
  filter_upwards [t.eventually u, t.eventually_gt_atTop 1, eventually_ge_atTop M,
    (tendsto_log_atTop.comp t).eventually_ge_atTop (7/δ)] with N small np mN big
  change 1 < (N:ℝ) at np
  change 7/δ ≤ log N at big
  have lp := log_pos np
  have pn := zero_lt_one.trans np
  simp only [Real.rpow_one,Real.norm_of_nonneg lp.le,
    Real.norm_of_nonneg (rpow_nonneg pn.le _)] at small
  intro i hi good
  let n := N+i
  have lo : (N:ℝ) ≤ n := by exact_mod_cast Nat.le_add_right N i
  have n0 := pn.trans_le lo
  have ln := log_pos (np.trans_le lo)
  have l : log n ≤ 2*log N := by
    have p := log_le_log n0 (show (n:ℝ)≤2*N by exact_mod_cast (show n ≤ 2*N by omega))
    rw [log_mul (by norm_num) pn.ne'] at p
    linarith [log_two_lt_d9, (div_le_iff₀ d).mp big, mul_le_mul_of_nonneg_right d' lp.le]
  obtain ⟨wl,wr⟩ := abs_le.mp (m n (mN.trans (Nat.le_add_right _ _)))
  have low : floorLength N (1/27500) ≤ (width n:ℝ) := by
    rw [floorLength,div_le_iff₀ (by positivity)]
    have f : 2*log n ≤ (N:ℝ)^(1/27500/2:ℝ) := by linarith
    linarith only [lo,wl,mul_le_mul_of_nonneg_right d' n0.le,
      mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (width n))]
  have cap : width n ≤ n := (Nat.sub_le _ _).trans (Nat.count_le Nat.Prime)
  have g := good (n^2) (n^2+width n) le_rfl (Nat.le_add_right _ _)
    (by change n^2+width n ≤ (n+1)^2; nlinarith)
    (by rw [Nat.cast_add,add_sub_cancel_left]; exact low)
  change log N * |(hits (n^2) (n^2+width n):ℝ) * (2*log n) - _| ≤ _ at g
  rw [←strict_hits,Nat.cast_add (n^2) (width n),add_sub_cancel_left] at g
  have v : |(a069160 n:ℝ)*(2*log n)-width n| ≤ δ*width n := by
    apply le_of_mul_le_mul_left _ lp
    linarith only [g,mul_le_mul_of_nonneg_right ((div_le_iff₀ d).mp big)
      (Nat.cast_nonneg (width n))]
  have w : (width n:ℝ)*log n ≤ 2*n := by
    linarith only [wr,mul_le_mul_of_nonneg_right d' n0.le,n0]
  change |(a069160 n:ℝ)*(2*(log n)^2)-n| ≤ 3*δ*n
  rw [abs_le]
  constructor <;> linarith only [wl,wr,mul_le_mul_of_nonneg_left w d.le,
    mul_le_mul_of_nonneg_right (abs_le.mp v).1 ln.le,
    mul_le_mul_of_nonneg_right (abs_le.mp v).2 ln.le]

/-- The prime count in the OEIS A069160 window is asymptotic to n/(2 log² n)
off at most N^0.79 exceptions in each sufficiently large dyadic block. -/
theorem a069160_asymptotic (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (((range N).filter fun i => ε*(N+i:ℕ) <
        |(a069160 (N+i) : ℝ) * (2*(log (N+i:ℕ))^2) - (N+i:ℕ)|).card:ℝ) ≤
          (N:ℝ)^(79/100:ℝ) := by
  let δ := min (ε/3) (1/2)
  filter_upwards [exceptional, width_approx δ (by unfold δ; positivity) (min_le_right _ _)]
    with N h g
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨m,b⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨m,fun ok => b.not_ge ((g i (mem_range.mp m) ok).trans ?_)⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [show δ ≤ ε/3 from min_le_left _ _]

#print axioms a069160_asymptotic

/-- Failures of positivity, including the exact strict upper endpoint. -/
theorem a069160_empty :
    ∀ᶠ N : ℕ in atTop,
      (((range N).filter fun i => a069160 (N+i) = 0).card:ℝ) ≤ (N:ℝ)^(79/100:ℝ) := by
  filter_upwards [a069160_asymptotic (1/2) (by norm_num),eventually_gt_atTop (0:ℕ)]
    with N h hn
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨m,b⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨m,?_⟩
  rw [b,Nat.cast_zero,zero_mul,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  have s : 0 < ((N+i:ℕ):ℝ) := by positivity
  linarith

/-- Strict interior of the left and right half-rows with integer endpoints. -/
def left (n : ℕ) := hits (n^2) (n^2+n)
def right (n : ℕ) := hits (n^2+n) (n^2+2*n)

def a094189 (n : ℕ) := ((Icc (n^2-n) (n^2)).filter Nat.Prime).card
def a159802 (m : ℕ) := ((Ico ((2*m)^2+1) ((2*m+1)^2-2*m)).filter Nat.Prime).card
def a159803 (m : ℕ) := ((Ico ((2*m+1)^2-2*m) ((2*m+1)^2)).filter Nat.Prime).card
def a159804 (m : ℕ) := ((Ico ((2*m-1)^2+1) ((2*m)^2-(2*m-1))).filter Nat.Prime).card
def a159805 (m : ℕ) := ((Ico ((2*m)^2-(2*m-1)) ((2*m)^2)).filter Nat.Prime).card

private lemma both_counts {N n : ℕ} (np : 1 < (N:ℝ)) (lo : N ≤ n)
    (good : reliable N n) :
    log N * |(left n:ℝ)*(2*log n)-n| ≤ 7*n ∧
    log N * |(right n:ℝ)*(2*log n)-n| ≤ 7*n := by
  have u : floorLength N (1/27500) ≤ (n:ℝ) :=
    (div_le_self (Nat.cast_nonneg _) (one_le_rpow np.le (by norm_num))).trans
      (Nat.cast_le.mpr lo)
  have l := good (n^2) (n^2+n) le_rfl (by omega) (by nlinarith)
    (by rw [Nat.cast_add,add_sub_cancel_left]; exact u)
  have e : ((n^2+2*n:ℕ):ℝ) - (n^2+n:ℕ) = n := by push_cast; ring
  have r := good (n^2+n) (n^2+2*n) (by omega) (by omega) (by nlinarith) (by rw [e]; exact u)
  rw [Nat.cast_add,add_sub_cancel_left] at l
  rw [e] at r
  exact ⟨l,r⟩

private lemma left_eq (n : ℕ) : HilliardMonotone.a n = left n := by
  rw [HilliardMonotone.a,HilliardMonotone.upper_endpoint]
  rfl

private lemma right_eq (n : ℕ) (hn : 1 < n) : a094189 (n+1) = right n := by
  unfold a094189 right hits
  have e : (n+1)^2-(n+1) = n^2+n := by
    apply Nat.sub_eq_of_eq_add
    ring
  rw [e]
  apply congrArg Finset.card
  ext p
  rw [Finset.mem_filter,Finset.mem_filter,mem_Icc,mem_Ioc]
  have s : (n+1)^2 = n^2+2*n+1 := by ring
  constructor
  · rintro ⟨⟨a,b⟩,hp⟩
    have v := hp.eq_one_or_self_of_dvd
    have l : p ≠ n^2+n := by
      intro eq
      have h := v n ⟨n+1, by rw [eq]; ring⟩
      rcases h with h|h <;> nlinarith
    have r : p ≠ (n+1)^2 := by
      intro eq
      have h := v (n+1) ⟨n+1, by rw [eq]; ring⟩
      rcases h with h|h <;> nlinarith
    exact ⟨⟨by omega,by omega⟩,hp⟩
  · rintro ⟨⟨a,b⟩,hp⟩
    exact ⟨⟨by omega,by omega⟩,hp⟩

private lemma even_eq (m : ℕ) :
    a159802 m = left (2*m) ∧ a159803 m = right (2*m) := by
  have e : (2*m+1)^2-2*m = (2*m)^2+2*m+1 := by apply Nat.sub_eq_of_eq_add; ring
  have f : (2*m+1)^2 = (2*m)^2+2*(2*m)+1 := by ring
  unfold a159802 a159803 left right hits
  rw [e, f]
  constructor <;> apply congrArg Finset.card <;> apply congrArg (filter Nat.Prime) <;>
    ext p <;> rw [mem_Ico, mem_Ioc] <;> omega

private lemma odd_eq (m : ℕ) :
    a159804 (m+1) = left (2*m+1) ∧ a159805 (m+1) = right (2*m+1) := by
  have e : (2*(m+1))^2-(2*(m+1)-1) = (2*m+1)^2+(2*m+1)+1 := by
    rw [show 2*(m+1)-1 = 2*m+1 by omega]
    apply Nat.sub_eq_of_eq_add
    ring
  have f : (2*(m+1))^2 = (2*m+1)^2+2*(2*m+1)+1 := by ring
  unfold a159804 a159805 left right hits
  rw [e, f, show 2*(m+1)-1 = 2*m+1 by omega]
  constructor <;> apply congrArg Finset.card <;> apply congrArg (filter Nat.Prime) <;>
    ext p <;> rw [mem_Ico, mem_Ioc] <;> omega

/-- Relative error in a half-row, on the scale n/(2 log n). -/
def accurate (ε : ℝ) (n c : ℕ) : Prop :=
  |(c:ℝ)*(2*log n)-n| ≤ ε*n

private lemma half_approx (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, N ≤ n → reliable N n →
      accurate ε n (left n) ∧ accurate ε n (right n) := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [t.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp t).eventually_ge_atTop (7/ε)] with N np big n lo h
  change 7/ε ≤ log N at big
  have lp := Real.log_pos (show 1 < (N:ℝ) from np)
  have r : 7*(n:ℝ) ≤ log N*(ε*n) := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ e).mp big) (Nat.cast_nonneg n)]
  obtain ⟨hl,hr⟩ := both_counts np lo h
  exact ⟨le_of_mul_le_mul_left (hl.trans r) lp, le_of_mul_le_mul_left (hr.trans r) lp⟩

/-- Simultaneous relative-error bounds for the short interval, the lower
half of the row n and the upper half indexed by n+1 in A094189. -/
def triple (ε : ℝ) (n : ℕ) : Prop :=
  |(a069160 n:ℝ) * (2 * (log n)^2) - n| ≤ ε*n ∧
  accurate ε n (HilliardMonotone.a n) ∧ accurate ε n (a094189 (n+1))

theorem three_intervals (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (((range N).filter fun i => ¬triple ε (N+i)).card:ℝ) ≤ (N:ℝ)^(79/100:ℝ) := by
  let δ := min (ε/3) (1/2)
  filter_upwards [exceptional, width_approx δ (by unfold δ; positivity) (min_le_right _ _),
    half_approx ε e, eventually_gt_atTop (1:ℕ)] with N h g v n1
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨m,b⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨m,?_⟩
  intro ok
  apply b
  unfold triple
  rw [left_eq, right_eq (N+i) (by omega)]
  refine ⟨(g i (mem_range.mp m) ok).trans ?_,v _ (Nat.le_add_right _ _) ok⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [show δ ≤ ε/3 from min_le_left _ _]

/-- In one pair of consecutive rows, the even row uses index m and
the odd row uses index m+1 in the OEIS definitions. -/
def four (ε : ℝ) (m : ℕ) : Prop :=
  (accurate ε (2*m) (a159802 m) ∧ accurate ε (2*m) (a159803 m)) ∧
  (accurate ε (2*m+1) (a159804 (m+1)) ∧ accurate ε (2*m+1) (a159805 (m+1)))

theorem four_bisections (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (((range N).filter fun i => ¬four ε (N+i)).card:ℝ) ≤ (2*(N:ℝ))^(79/100:ℝ) := by
  have t : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop_mono (f:=fun N : ℕ => N) (fun N => by omega) tendsto_id
  filter_upwards [t.eventually exceptional, t.eventually (half_approx ε e)] with N h v
  change (((range (2*N)).filter fun j => ¬reliable (2*N) (2*N+j)).card:ℝ) ≤
    ((2*N:ℕ):ℝ)^(79/100:ℝ) at h
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  apply le_trans _ h
  apply Nat.cast_le.mpr
  let f (i : ℕ) := if reliable (2*N) (2*N+2*i) then 2*i+1 else 2*i
  apply card_le_card_of_injOn f
  · intro i hi
    obtain ⟨m,bad⟩ := mem_filter.mp hi
    have iN := mem_range.mp m
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · unfold f
      split <;> omega
    · intro ok
      apply bad
      unfold four
      rw [(even_eq _).1,(even_eq _).2,(odd_eq _).1,(odd_eq _).2,
        show 2*(N+i)=2*N+2*i by omega]
      unfold f at ok
      split at ok
      · rename_i h0
        exact ⟨v _ (by omega) h0,v _ (by omega) (by rwa [Nat.add_assoc])⟩
      · contradiction
  · intro i hi j hj eq
    change f i = f j at eq
    unfold f at eq
    split at eq <;> split at eq <;> omega

#print axioms a069160_empty
#print axioms three_intervals
#print axioms four_bisections
end HalfRows
end
end

theorem RichLabels.same_statement (p : ℕ) :
    RichLabels.qualifies p ↔ OMA.S_oeis_a111252.SurroundingSquareGapPrime p := Iff.rfl
#print axioms RichLabels.same_statement
