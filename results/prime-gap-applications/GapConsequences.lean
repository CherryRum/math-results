import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From a prime-gap moment and a composite sum to three target estimates

Yulin Liu, with assistance from OpenAI Codex.
The definition of primeGap and the target types are adapted from Formal Conjectures,
Copyright 2026 The Formal Conjectures Authors, Apache-2.0.

Only Mathlib is imported. The two analytic inputs are stated as hypotheses.
-/

noncomputable section
open Filter Real Finset Asymptotics
open scoped Topology Classical

def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

namespace GapConsequences

def moment (N : ℕ) : ℝ := ((∑ n ∈ range N, primeGap n ^ 2 : ℕ) : ℝ)

/-- The fourth-logarithm upper-bound variant of Erdős 233. -/
def FourthLog : Prop :=
  moment =O[atTop] fun N : ℕ => (N : ℝ) * (log N)^4

/-- An eventual bound for every coefficient above 7/12 implies FourthLog. -/
theorem fourthLog_of_indexed (h : ∀ B : ℝ, 7/12 < B →
    ∀ᶠ N : ℕ in atTop, moment N < B*N*(log N)^4) : FourthLog := by
  apply IsBigO.of_bound 1
  filter_upwards [h 1 (by norm_num)] with N hn
  have h0 : 0 ≤ moment N := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity), one_mul]
  simpa only [one_mul] using hn.le

/-- A little-o hypothesis at exponent 1+δ suffices for exponent (1+δ)/2 on individual gaps. -/
theorem gap_of_small_moment (δ : ℝ) (small :
    moment =o[atTop] fun N : ℕ => (N : ℝ) * (N : ℝ)^δ) :
    ∀ᶠ n : ℕ in atTop, (primeGap n : ℝ) ≤
      (Nat.nth Nat.Prime n : ℝ) ^ ((1+δ)/2) := by
  have tend : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_add_right i 2).trans (Nat.add_two_le_nth_prime i))
      tendsto_id
  filter_upwards [tend.eventually (small.bound (show (0 : ℝ) < 1 by norm_num))] with n h
  let p := Nat.nth Nat.Prime n
  have q : n+2 ≤ p := Nat.add_two_le_nth_prime n
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have ls : (primeGap n)^2 ≤ ∑ j ∈ range p, (primeGap j)^2 :=
    Finset.single_le_sum (f:=fun j => primeGap j ^ 2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : n < p))
  have r : (primeGap n:ℝ)^2 ≤ moment p := by unfold moment; exact_mod_cast ls
  change ‖moment p‖ ≤ 1 * ‖(p:ℝ)*(p:ℝ)^δ‖ at h
  rw [Real.norm_of_nonneg (show 0 ≤ moment p from Nat.cast_nonneg _),
      Real.norm_of_nonneg (by positivity), one_mul] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Real.rpow_mul_natCast hp.le,
    show ((1+δ)/2)*(↑(2:ℕ):ℝ)=1+δ by push_cast; ring, Real.rpow_add hp, Real.rpow_one]
  exact r.trans h

/-- The same fourth-logarithm input gives a pointwise bound for every exponent above 1/2. -/
theorem gap_above_half (h : FourthLog) (a : ℝ) (ha : 1/2 < a) :
    ∀ᶠ n : ℕ in atTop, (primeGap n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ)^a := by
  let δ := 2*a-1
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hlog : (fun x : ℝ => (log x)^4) =o[atTop] fun x : ℝ => x ^ δ := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (4:ℕ) hd
  have hn := hlog.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm := (isBigO_refl (fun N : ℕ => (N : ℝ)) atTop).mul_isLittleO hn
  have hb := gap_of_small_moment δ (IsBigO.trans_isLittleO h hm)
  rwa [show (1+δ)/2=a by dsimp [δ]; ring] at hb

theorem bhp_of_fourthLog (h : FourthLog) :
    (fun n : ℕ => (primeGap n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) ^ (0.525 : ℝ)) := by
  apply IsBigO.of_bound 1
  filter_upwards [gap_above_half h 0.525 (by norm_num)] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact hn

/-- The large-C composite-only estimate, with the starting threshold allowed to depend on C. -/
def CompositeEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ C : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
    |(∑ n ∈ (Icc ⌈x⌉₊ ⌊x + C * √x * (log x)^2⌋₊).filter
      (fun n => ¬n.Prime ∧ 1 < n), (n.minFac : ℝ) / n) - 4*C| ≤ ε * √C

theorem composite_lower (estimate : CompositeEstimate) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
      3*C ≤ ∑ n ∈ (Icc ⌈x⌉₊ ⌊x + C * √x * (log x)^2⌋₊).filter
        (fun n => ¬n.Prime ∧ 1 < n), (n.minFac : ℝ) / n := by
  filter_upwards [estimate 1 (by norm_num), eventually_ge_atTop (1:ℝ)] with C h hc
  have s : √C ≤ C := Real.sqrt_le_self_iff.mpr (Or.inr hc)
  filter_upwards [h] with x hx
  linarith only [s,(abs_le.mp hx).1]

theorem erdos462_of_composites (estimate : CompositeEstimate) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c ≤ ∑ n ∈ Finset.Icc x
        ⌊(x : ℝ) + C * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n := by
  obtain ⟨C, h, hp⟩ := ((composite_lower estimate).and (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨C,3*C,hp,by positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h] with x hx
  rw [Nat.ceil_natCast] at hx
  exact hx.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by positivity))

#print axioms fourthLog_of_indexed
#print axioms gap_of_small_moment
#print axioms gap_above_half
#print axioms bhp_of_fourthLog
#print axioms composite_lower
#print axioms erdos462_of_composites

end GapConsequences
