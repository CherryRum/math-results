import Applications
import Mathlib.Tactic.Choose

/-!
# Simultaneous occupation near p and p/2 and a weak Brocard-type result

Yulin Liu, with assistance from OpenAI Codex.
The analytic input is the dyadic exceptional-set estimate in A111252.
This version allows all shifts through floor(N^(1/5)).
-/

namespace ConjectureLab
open Finset

noncomputable abbrev primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- Number of primes strictly between two natural numbers. -/
def primeCount (a b : ℕ) : ℕ := ((Ioo a b).filter Nat.Prime).card

/-- The open interval from n² to (n+1)² contains a prime. -/
def SquareRow (n : ℕ) : Prop :=
  ∃ p : ℕ, n^2 < p ∧ p < (n+1)^2 ∧ p.Prime

theorem primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Choosing a witness in each disjoint row gives a lower bound for the whole block. -/
theorem rows_lower_bound {a b m : ℕ} (hab : a + m ≤ b)
    (h : ∀ k : ℕ, a ≤ k → k < a + m → SquareRow k) :
    m ≤ primeCount (a^2) (b^2) := by
  let s := Ico a (a+m)
  have hs : ∀ k ∈ s, ∃ p : ℕ, k^2 < p ∧ p < (k+1)^2 ∧ p.Prime :=
    fun k hk => h k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
  choose! f hf using hs
  have lt : ∀ i ∈ s, ∀ j ∈ s, i < j → f i < f j := by
    intro i hi j hj hij
    exact ((hf i hi).2.1.trans_le (Nat.pow_le_pow_left hij 2)).trans (hf j hj).1
  have size : s.card = m := by simp [s]
  unfold primeCount
  refine le_trans (le_of_eq size.symm) ?_
  apply card_le_card_of_injOn f
  · intro i hi
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    obtain ⟨x,y,z⟩ := hf i hi
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨(Nat.pow_le_pow_left l 2).trans_lt x,
      y.trans_le (Nat.pow_le_pow_left (show i+1 ≤ b by omega) 2)⟩, z⟩
  · intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun hji => (lt j hj i hi hji).ne he.symm)
      (le_of_not_gt fun hij => (lt i hi j hj hij).ne he)

end ConjectureLab

open Finset Filter
open scoped Topology Classical
noncomputable section
namespace SquareLabels
open LabelCount
set_option maxHeartbeats 1500000
variable {a m N q : ℕ} {H : Finset ℕ}

def occupied (n : ℕ) := ∃ p : ℕ, p.Prime ∧ n^2 < p ∧ p < (n+1)^2
def missing (N K : ℕ) := (Ico N (N+K)).filter fun n => ¬occupied n

def selected (a m N : ℕ) (H : Finset ℕ) :=
  (band a m N).filter fun q => ∀ d ∈ H, occupied (q/2+d)
def lose (a m N d : ℕ) := (band a m N).filter fun q => ¬occupied (q/2+d)

lemma odd (h : q ∈ band a m N) (_hn : 1 ≤ N) : 2*(q/2)+1 = q := by
  obtain ⟨pr,_,l,_⟩ := in_band h
  have := pr.eq_two_or_odd
  omega

lemma loss (a m : ℕ) (hn : 1 ≤ N) (h : ∀ d ∈ H, d ≤ N) :
    (band a m N).card ≤ (selected a m N H).card + H.card * (missing N (2*N)).card := by
  have cover : band a m N ⊆ selected a m N H ∪ H.biUnion (lose a m N) := by
    intro q j
    by_cases e : ∀ d ∈ H, occupied (q/2+d)
    · exact mem_union_left _ (mem_filter.mpr ⟨j,e⟩)
    push Not at e
    obtain ⟨d,i,u⟩ := e
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,i,mem_filter.mpr ⟨j,u⟩⟩)
  have one (d : ℕ) (hd : d ∈ H) : (lose a m N d).card ≤ (missing N (2*N)).card := by
    apply card_le_card_of_injOn (fun q => q/2+d)
    · intro q j
      obtain ⟨i,e⟩ := mem_filter.mp j
      obtain ⟨_,_,l,u⟩ := in_band i
      have := h d hd
      have := odd i hn
      exact mem_filter.mpr ⟨mem_Ico.mpr (show N ≤ q/2+d ∧ q/2+d < N+2*N by omega),e⟩
    intro u i v j e
    change u/2+d = v/2+d at e
    have := odd (mem_filter.mp i).1 hn
    have := odd (mem_filter.mp j).1 hn
    omega
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ H, (missing N (2*N)).card := sum_le_sum one
    _ = _ := by simp

def Vacancies := ∀ᶠ N : ℕ in atTop, ((missing N (2*N)).card:ℝ) ≤
    8*N/(N:ℝ)^(21/100:ℝ)

def Family (D : ℕ → Finset ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, (∀ d ∈ D N, d ≤ N) ∧ ((D N).card:ℝ) ≤ 2*(N:ℝ)^(1/5:ℝ)

lemma cost {D : ℕ → Finset ℕ} (v : Vacancies) (g : Family D) :
    Tendsto (fun N => ((D N).card:ℝ)*(missing N (2*N)).card*Real.log N/N)
      atTop (𝓝 0) := by
  have u := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/100)).tendsto_div_nhds_zero
  have lim := (u.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 16
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with N j
    have := Real.log_pos (show (1:ℝ) < N by exact_mod_cast j)
    positivity
  filter_upwards [v,g,eventually_gt_atTop (1:ℕ)] with N a b j
  have np : 0 < (N:ℝ) := by positivity
  have lp := Real.log_pos (show (1:ℝ) < N by exact_mod_cast j)
  calc
    _ ≤ 2*(N:ℝ)^(1/5:ℝ)*(8*N/(N:ℝ)^(21/100:ℝ))*Real.log N/N := by
      have d := b.2
      gcongr
    _ = 16*(Real.log N/(N:ℝ)^(1/100:ℝ)) := by
      rw [show (21/100:ℝ) = 1/5+1/100 by norm_num,Real.rpow_add np]
      field_simp; ring

theorem densityOf [NeZero m] {D : ℕ → Finset ℕ} (v : Vacancies) (ha : a.Coprime m)
    (g : Family D) :
    Tendsto (fun N => ((selected a m N (D N)).card:ℝ)*Real.log N/N)
      atTop (𝓝 (2/(m.totient:ℝ))) := by
  have l := (bandLimit ha).sub (cost v g)
  rw [sub_zero] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l (bandLimit ha)
  · filter_upwards [g,eventually_gt_atTop (1:ℕ)] with N u hn
    have p := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
    have e : ((band a m N).card:ℝ) ≤ (selected a m N (D N)).card +
        ((D N).card:ℝ)*(missing N (2*N)).card := by exact_mod_cast loss a m hn.le u.1
    rw [sub_le_iff_le_add,←add_div,←add_mul]
    gcongr
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hn
  have p := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have sub : selected a m N (D N) ⊆ band a m N := filter_subset _ _
  have := card_le_card sub
  gcongr


/-- Cover empty rows in [N,3N) by two dyadic blocks. -/
lemma missing_card (N : ℕ) :
    (missing N (2*N)).card ≤ (PrimeBand.gaps N).card + (PrimeBand.gaps (2*N)).card := by
  let A := (PrimeBand.gaps N).image (fun i => N+i)
  let B := (PrimeBand.gaps (2*N)).image (fun i => 2*N+i)
  have cover : missing N (2*N) ⊆ A ∪ B := by
    intro n hn
    obtain ⟨m,h⟩ := mem_filter.mp hn
    obtain ⟨l,u⟩ := mem_Ico.mp m
    by_cases t : n < 2*N
    · have eq : N + (n-N) = n := by omega
      refine mem_union_left _ (mem_image.mpr ⟨n-N,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,eq⟩)
      rw [eq]
      exact h
    · have eq : 2*N + (n-2*N) = n := by omega
      refine mem_union_right _ (mem_image.mpr ⟨n-2*N,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,eq⟩)
      rw [eq]
      exact h
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem uniformVacancies : Vacancies := by
  have t : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by simp; omega) tendsto_id
  have uniform : PrimeBand.Dyadic := LocalLegendre.Hybrid.square_gap_bound
  filter_upwards [uniform, t.eventually uniform, eventually_ge_atTop (1:ℕ)] with N a b hn
  have np : 0 < (N:ℝ) := by positivity
  have h : ((missing N (2*N)).card:ℝ) ≤
      (PrimeBand.gaps N).card + ((PrimeBand.gaps (2*N)).card:ℝ) := by
    exact_mod_cast missing_card N
  change ((PrimeBand.gaps (2*N)).card:ℝ) ≤ ((2*N:ℕ):ℝ)^(79/100:ℝ) at b
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) np.le] at b
  have z : (2:ℝ)^(79/100:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (79/100:ℝ) ≤ 1)
  have upper := b.trans (mul_le_mul_of_nonneg_right z (by positivity))
  have v : ((missing N (2*N)).card:ℝ) ≤ 8*(N:ℝ)^(79/100:ℝ) := by
    linarith only [h,a,upper,show 0 ≤ (N:ℝ)^(79/100:ℝ) by positivity]
  apply v.trans
  rw [le_div_iff₀ (by positivity), mul_assoc, ← Real.rpow_add np,
      show (79/100:ℝ)+21/100=1 by norm_num, Real.rpow_one]

/-- The shifts may be arbitrary and may change with N. -/
theorem many [NeZero m] (ha : a.Coprime m) {D : ℕ → Finset ℕ} (g : Family D) :
    Tendsto (fun N => ((selected a m N (D N)).card:ℝ)*Real.log N/N)
      atTop (𝓝 (2/(m.totient:ℝ))) :=
  densityOf uniformVacancies ha g

def run (N : ℕ) := Icc 0 ⌊(N:ℝ)^(1/5:ℝ)⌋₊

theorem runFamily : Family run := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N h
  have p : (1:ℝ) ≤ N := by exact_mod_cast h
  have l := Real.one_le_rpow p (by norm_num : (0:ℝ) ≤ 1/5)
  have u := Real.rpow_le_rpow_of_exponent_le p (by norm_num : (1/5:ℝ) ≤ 1)
  rw [Real.rpow_one] at u
  have v := Nat.floor_le (show 0 ≤ (N:ℝ)^(1/5:ℝ) by positivity)
  constructor
  · intro d j
    exact (mem_Icc.mp j).2.trans (by exact_mod_cast v.trans u)
  unfold run
  rw [Nat.card_Icc,Nat.sub_zero]
  push_cast
  linarith

theorem runs [NeZero m] (ha : a.Coprime m) :
    Tendsto (fun N => ((selected a m N (run N)).card:ℝ)*Real.log N/N)
      atTop (𝓝 (2/(m.totient:ℝ))) := many ha runFamily

end SquareLabels
end

open Finset Filter ConjectureLab
open scoped Classical Topology
noncomputable section
namespace PairRows
open SquareLabels LabelCount
set_option maxHeartbeats 1600000
variable {a m p N : ℕ}

def dual (a m N : ℕ) := (selected a m N (run N)).filter fun p => ∀ d ∈ run N, occupied (p+d)
def lossAt (a m N d : ℕ) := (selected a m N (run N)).filter fun p => ¬occupied (p+d)

lemma lossBoth (g : ∀ d ∈ run N, d ≤ N) (a m : ℕ) :
    (selected a m N (run N)).card ≤ (dual a m N).card +
      (run N).card * (missing (2*N) (2*(2*N))).card := by
  have cover : selected a m N (run N) ⊆ dual a m N ∪ (run N).biUnion (lossAt a m N) := by
    intro p j
    by_cases h : ∀ d ∈ run N, occupied (p+d)
    · exact mem_union_left _ (mem_filter.mpr ⟨j,h⟩)
    push Not at h
    obtain ⟨d,i,e⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,i,mem_filter.mpr ⟨j,e⟩⟩)
  have one (d : ℕ) (i : d ∈ run N) :
      (lossAt a m N d).card ≤ (missing (2*N) (2*(2*N))).card := by
    apply card_le_card_of_injOn (fun p => p+d)
    · intro p j
      obtain ⟨k,r⟩ := mem_filter.mp j
      obtain ⟨_,_,l,u⟩ := in_band (mem_filter.mp k).1
      have := g d i
      exact mem_filter.mpr ⟨mem_Ico.mpr (show 2*N ≤ p+d ∧ p+d < 2*N+2*(2*N) by omega), r⟩
    intro p _ q _ e
    exact Nat.add_right_cancel e
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ run N, (missing (2*N) (2*(2*N))).card := sum_le_sum one
    _ = _ := by simp

lemma costBoth :
    Tendsto (fun N => ((run N).card:ℝ)*(missing (2*N) (2*(2*N))).card*Real.log N/N)
      atTop (𝓝 0) := by
  have u := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/100)).tendsto_div_nhds_zero
  have lim := (u.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 32
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with N j
    have := Real.log_pos (show (1:ℝ) < N by exact_mod_cast j)
    positivity
  have t : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by simp; omega) tendsto_id
  filter_upwards [t.eventually uniformVacancies,runFamily,eventually_gt_atTop (1:ℕ)] with N a b j
  have np : 0 < (N:ℝ) := by positivity
  have lp := Real.log_pos (show (1:ℝ) < N by exact_mod_cast j)
  push_cast at a
  have e : 8*(2*(N:ℝ))/(2*N:ℝ)^(21/100:ℝ) ≤ 8*(2*N)/(N:ℝ)^(21/100:ℝ) := by
    gcongr
    linarith
  have := a.trans e
  calc
    _ ≤ 2*(N:ℝ)^(1/5:ℝ)*(8*(2*N)/(N:ℝ)^(21/100:ℝ))*Real.log N/N := by
      have d := b.2
      gcongr
    _ = 32*(Real.log N/(N:ℝ)^(1/100:ℝ)) := by
      rw [show (21/100:ℝ) = 1/5+1/100 by norm_num,Real.rpow_add np]
      field_simp; ring

theorem density [NeZero m] (ha : a.Coprime m) :
    Tendsto (fun N => ((dual a m N).card:ℝ)*Real.log N/N)
      atTop (𝓝 (2/(m.totient:ℝ))) := by
  have l := (runs ha).sub (costBoth)
  rw [sub_zero] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l (runs ha)
  · filter_upwards [runFamily,eventually_gt_atTop (1:ℕ)] with N u hn
    have p := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
    have e : ((selected a m N (run N)).card:ℝ) ≤ (dual a m N).card +
        ((run N).card:ℝ)*(missing (2*N) (2*(2*N))).card := by exact_mod_cast lossBoth u.1 a m
    rw [sub_le_iff_le_add,←add_div,←add_mul]
    gcongr
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hn
  have p := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have sub : dual a m N ⊆ selected a m N (run N) := filter_subset _ _
  have := card_le_card sub
  gcongr

lemma gap {K r : ℕ} (pr : p.Prime) (h : p ≡ 1 [MOD K.factorial])
    (u : p < r) (v : r.Prime) : p+K ≤ r := by
  by_contra! a
  let d := r-p
  have s : 0 < d := by unfold d; omega
  have t : d+1 ≤ K := by unfold d; omega
  have l := (h.of_dvd (Nat.dvd_factorial (Nat.succ_pos d) t)).add_right d
  rw [show p+d=r by unfold d;omega,Nat.add_comm 1 d] at l
  have j := Nat.modEq_zero_iff_dvd.mp (l.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have := pr.two_le
  have := v.eq_one_or_self_of_dvd _ j
  unfold d at *
  omega

theorem strong (K : ℕ) :
    {i : ℕ | K ≤ primeCount (primeAt i ^ 2) (primeAt (i+1) ^ 2) ∧
       primeAt i ≡ 1 [MOD K.factorial] ∧
       ∀ d : ℕ, d ≤ K → occupied (primeAt i/2+d) ∧ occupied (primeAt i+d)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  have : NeZero K.factorial := ⟨(Nat.factorial_pos _).ne'⟩
  have h := density (Nat.coprime_one_left K.factorial)
  have a : 0 < K.factorial.totient := Nat.totient_pos.mpr (Nat.factorial_pos _)
  have y := h.eventually (lt_mem_nhds (by positivity : (0:ℝ)<2/K.factorial.totient))
  have w := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,f,u,n⟩ := (y.and ((w.eventually_ge_atTop (K:ℝ)).and
    (eventually_ge_atTop (primeAt B)))).exists
  have ne : (dual 1 K.factorial N).Nonempty := by
    by_contra! e
    simp [e] at f
  obtain ⟨p,j⟩ := ne
  obtain ⟨k,c⟩ := mem_filter.mp j
  obtain ⟨b,e⟩ := mem_filter.mp k
  obtain ⟨pr,res,l,_⟩ := in_band b
  have R (d : ℕ) (hd : d ≤ K) : d ∈ run N := mem_Icc.mpr ⟨Nat.zero_le _,hd.trans (Nat.le_floor u)⟩
  let i := Nat.count Nat.Prime p
  have pi : primeAt i = p := Nat.nth_count pr
  have v : p < primeAt (i+1) := by rw [← pi]; exact primeAt_strictMono (by omega)
  refine ⟨i,?_,primeAt_strictMono.lt_iff_lt.mp (show primeAt B < primeAt i by omega)⟩
  change K ≤ primeCount (primeAt i ^ 2) (primeAt (i+1) ^ 2) ∧ _
  rw [pi]
  refine ⟨rows_lower_bound (gap pr res v (Nat.prime_nth_prime _)) ?_,res,
    fun d hd => ⟨e d (R d hd),c d (R d hd)⟩⟩
  intro t a b
  have h := c (t-p) (R _ (by omega))
  rw [show p+(t-p)=t by omega] at h
  obtain ⟨q,g,x,y⟩ := h
  exact ⟨q,x,y,g⟩

theorem weak_brocard : {i : ℕ | 4 ≤ primeCount (primeAt i ^ 2) (primeAt (i+1) ^ 2)}.Infinite :=
  by
  refine (strong 4).mono ?_
  intro i h
  exact h.1

#print axioms density
#print axioms strong
#print axioms weak_brocard
end PairRows

end
