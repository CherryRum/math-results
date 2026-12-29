import Mathlib.NumberTheory.LSeries.WeakPNT
import RunAllStarts

/-!
# Occupied square intervals of prime width

Yulin Liu. Application proof for OEIS A111252 and the companion predicate
from A111213. See NOTICE.md for the analytic work used here.
This file contains the complete application layer and imports the bundled
unconditional analytic theorem in RunAllStarts. It requires Lean 4.36.0.
-/

open Finset Filter
open scoped Topology Classical
noncomputable section
namespace SquareLabels
open LocalLegendre.RunFifth (missing)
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

end SquareLabels
end

open Finset Filter
open scoped Topology Classical
noncomputable section
namespace SquareLabels
open LocalLegendre.RunFifth (missing)
set_option maxHeartbeats 1500000
variable {a m N q : ℕ} {H : Finset ℕ}

def occupied (n : ℕ) := ∃ p : ℕ, p.Prime ∧ n^2 < p ∧ p < (n+1)^2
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
    8*N/(N:ℝ)^(27/200000:ℝ)

def Family (D : ℕ → Finset ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, (∀ d ∈ D N, d ≤ N) ∧ ((D N).card:ℝ) ≤ 2*(N:ℝ)^(1/10000:ℝ)

lemma cost {D : ℕ → Finset ℕ} (v : Vacancies) (g : Family D) :
    Tendsto (fun N => ((D N).card:ℝ)*(missing N (2*N)).card*Real.log N/N)
      atTop (𝓝 0) := by
  have u := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<7/200000)).tendsto_div_nhds_zero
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
    _ ≤ 2*(N:ℝ)^(1/10000:ℝ)*(8*N/(N:ℝ)^(27/200000:ℝ))*Real.log N/N := by
      have d := b.2
      gcongr
    _ = 16*(Real.log N/(N:ℝ)^(7/200000:ℝ)) := by
      rw [show (27/200000:ℝ) = 1/10000+7/200000 by norm_num,Real.rpow_add np]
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

end SquareLabels
end

open Finset Filter
open scoped Topology Classical
noncomputable section
namespace SquareLabels
open LocalLegendre.RunFifth (missing)
set_option maxHeartbeats 1500000
variable {a m N q : ℕ} {H : Finset ℕ}

/-- Previously proved all-starts theorem, specialized to one block of length 2N. -/
theorem uniformVacancies : Vacancies := by
  filter_upwards [LocalLegendre.RunAllStarts.longer, eventually_ge_atTop (1:ℕ)] with N v n
  have h : (N:ℝ)^(39973/200000+27/200000:ℝ) ≤ ↑(2*N:ℕ) := by
    have h' := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ N by exact_mod_cast n)
      (show (39973/200000+27/200000:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h'
    push_cast
    linarith
  apply (v (2*N) _ (by norm_num) le_rfl h).trans
  push_cast
  exact le_of_eq (by ring)

/-- The shifts may be arbitrary and may change with N. -/
theorem many [NeZero m] (ha : a.Coprime m) {D : ℕ → Finset ℕ} (g : Family D) :
    Tendsto (fun N => ((selected a m N (D N)).card:ℝ)*Real.log N/N)
      atTop (𝓝 (2/(m.totient:ℝ))) :=
  densityOf uniformVacancies ha g

def run (N : ℕ) := Icc 0 ⌊(N:ℝ)^(1/10000:ℝ)⌋₊

theorem runFamily : Family run := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N h
  have p : (1:ℝ) ≤ N := by exact_mod_cast h
  have l := Real.one_le_rpow p (by norm_num : (0:ℝ) ≤ 1/10000)
  have u := Real.rpow_le_rpow_of_exponent_le p (by norm_num : (1/10000:ℝ) ≤ 1)
  rw [Real.rpow_one] at u
  have v := Nat.floor_le (show 0 ≤ (N:ℝ)^(1/10000:ℝ) by positivity)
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

theorem abundant [NeZero m] (ha : a.Coprime m) :
    ∀ᶠ N : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ q ≡ a [MOD m] ∧ 2*N < q ∧ q ≤ 4*N ∧
      ∀ d : ℕ, d ≤ ⌊(N:ℝ)^(1/10000:ℝ)⌋₊ → occupied (q/2+d) := by
  have t : 0 < m.totient := Nat.totient_pos.mpr (NeZero.pos m)
  have b := (runs ha).eventually (lt_mem_nhds (by positivity : (0:ℝ)<2/m.totient))
  filter_upwards [b] with N hn
  have ne : (selected a m N (run N)).Nonempty := by
    by_contra! e
    simp [e] at hn
  obtain ⟨q,hq⟩ := ne
  obtain ⟨j,g⟩ := mem_filter.mp hq
  obtain ⟨p,c,v,u⟩ := in_band j
  exact ⟨q,p,c,v,u,fun d hd => g d (mem_Icc.mpr ⟨Nat.zero_le d,hd⟩)⟩

/-- Distinct prime widths occur, even in every fixed reduced residue class. -/
theorem widths [NeZero m] (ha : a.Coprime m) :
    {q : ℕ | q.Prime ∧ q ≡ a [MOD m] ∧ ∃ k : ℕ, 2*k+1 = q ∧ occupied k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N,⟨q,pr,r,j,_,g⟩,u⟩ := ((abundant ha).and (eventually_gt_atTop B)).exists
  have := pr.eq_two_or_odd
  exact ⟨q,⟨pr,r,q/2,by omega,by simpa using g 0 (Nat.zero_le _)⟩,by omega⟩

theorem witnesses (B : ℕ) : ∃ p k : ℕ, B < p ∧ p.Prime ∧
    k^2 < p ∧ p < (k+1)^2 ∧ (2*k+1).Prime := by
  obtain ⟨N,⟨q,pr,_,j,_,g⟩,u⟩ :=
    ((abundant (a := 1) (m := 1) (by decide)).and (eventually_gt_atTop B)).exists
  have := pr.eq_two_or_odd
  have r : 2*(q/2)+1 = q := by omega
  obtain ⟨p,hp,l,v⟩ := g 0 (Nat.zero_le _)
  rw [Nat.add_zero] at l v
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) (q/2)
  exact ⟨p,q/2,by omega,hp,l,v,by rw [r];exact pr⟩
end SquareLabels

/- Public predicate shapes, checked against the statements by @cjchaffin and @unserus
   in lefttosolve2/open-math-agents. Both conclusions are proved here. -/
namespace OMA.S_oeis_a111252
def SurroundingSquareGapPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, k ^ 2 < p ∧ p < (k + 1) ^ 2 ∧ ((k + 1) ^ 2 - k ^ 2).Prime

theorem main : {p : ℕ | SurroundingSquareGapPrime p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,k,h,pr,l,v,w⟩ := SquareLabels.witnesses B
  refine ⟨p,⟨pr,k,l,v,?_⟩,h⟩
  rwa [show (k+1)^2-k^2 = 2*k+1 by rw [show (k+1)^2=k^2+(2*k+1) by ring];omega]
end OMA.S_oeis_a111252

namespace OMA.S_oeis_a111213
def contributing : Set ℕ := {p : ℕ | p.Prime ∧ (2 * Nat.sqrt p + 1).Prime}

theorem main : contributing.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,k,h,pr,l,v,w⟩ := SquareLabels.witnesses B
  have e : p.sqrt = k := by
    rw [sq] at l v
    have u := Nat.sqrt_lt.mpr v
    have d : ¬p.sqrt < k := fun i => l.not_ge (Nat.sqrt_lt.mp i).le
    omega
  exact ⟨p,⟨pr,by rw [e];exact w⟩,h⟩
end OMA.S_oeis_a111213
end

namespace HilliardCheck

theorem gap (k : ℕ) : (k + 1) ^ 2 - k ^ 2 = 2 * k + 1 := by
  rw [show (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) by ring]
  omega

theorem samePrime (p : ℕ) :
    OMA.S_oeis_a111252.SurroundingSquareGapPrime p ↔
    p ∈ OMA.S_oeis_a111213.contributing := by
  change _ ↔ p.Prime ∧ (2 * p.sqrt + 1).Prime
  constructor
  · rintro ⟨hp, k, hlo, hhi, hw⟩
    rw [sq] at hlo hhi
    have hu := Nat.sqrt_lt.mpr hhi
    have hl := Nat.le_sqrt.mpr hlo.le
    have heq : p.sqrt = k := by omega
    rw [gap] at hw
    exact ⟨hp, heq.symm ▸ hw⟩
  · rintro ⟨hp, hw⟩
    have hne : p.sqrt ^ 2 ≠ p := by
      intro h
      have := (hp.pow_eq_iff.mp h).2
      omega
    refine ⟨hp, p.sqrt, lt_of_le_of_ne (Nat.sqrt_le' p) hne, Nat.lt_succ_sqrt' p, ?_⟩
    rwa [gap]

end HilliardCheck

/-- A second derivation, via pointwise equivalence of the two predicates. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a111252.main := by
  exact OMA.S_oeis_a111213.main.mono fun p hp => (HilliardCheck.samePrime p).mpr hp

#print axioms SquareLabels.many
#print axioms SquareLabels.runs
#print axioms SquareLabels.widths
#print axioms HilliardCheck.samePrime
#print axioms OMA.S_oeis_a111213.main
#print axioms OMA.S_oeis_a111252.main
#print axioms OMA.solution
