import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A111252 from a power saving on empty square intervals

Yulin Liu. The proof uses Chebyshev's lower bound up to N², discards widths
at most 2N, then injects each remaining failed width into an empty interval.
This file is a Mathlib-only reduction. Its analytic hypothesis is explicit.
Bridge.lean proves that hypothesis in the full Lean 4.36.0 development.
The predicate is credited to @cjchaffin in lefttosolve2/open-math-agents.
-/

namespace PrimeWidth
open Filter Finset
open scoped Classical
noncomputable section

def SurroundingSquareGapPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, k ^ 2 < p ∧ p < (k + 1) ^ 2 ∧ ((k + 1) ^ 2 - k ^ 2).Prime

def vacant (N : ℕ) : Finset ℕ :=
  (Ico N (N + N^2)).filter fun k => ¬∃ p : ℕ, p.Prime ∧ k^2 < p ∧ p < (k+1)^2

/-- A sufficient analytic estimate. This is a definition, with a proof in the full project. -/
def Sparse : Prop :=
  ∀ᶠ N : ℕ in atTop, ((vacant N).card : ℝ) ≤ 4 * (N:ℝ)^2 / (N:ℝ)^(27/200000:ℝ)

/-- A finite alternative, with no hypothesis on the number of empty intervals. -/
theorem count_or_witness (N : ℕ) (hn : 2 ≤ N) :
    Nat.primeCounting (N^2) ≤ 2*N+1+(vacant N).card ∨
      ∃ p : ℕ, SurroundingSquareGapPrime p ∧ N < p := by
  classical
  by_cases e : ∃ p : ℕ, SurroundingSquareGapPrime p ∧ N < p
  · exact Or.inr e
  left
  let S := (Nat.primesLE (N^2)).filter fun q => 2*N < q
  have inj : S.card ≤ (vacant N).card := by
    apply card_le_card_of_injOn (fun q => q/2)
    · intro q h
      obtain ⟨hq,lt⟩ := mem_filter.mp h
      obtain ⟨mx,pr⟩ := Nat.mem_primesLE.mp hq
      have odd := pr.eq_two_or_odd
      change q/2 ∈ vacant N
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      rintro ⟨p,hp,lo,hi⟩
      have eq : (q/2+1)^2 - (q/2)^2 = q := by
        rw [show (q/2+1)^2 = (q/2)^2 + (2*(q/2)+1) by ring]
        omega
      have := Nat.le_self_pow (by decide : 2 ≠ 0) (q/2)
      exact e ⟨p,⟨hp,q/2,lo,hi,by rw [eq]; exact pr⟩,by omega⟩
    intro q i r j h
    obtain ⟨hq,lq⟩ := mem_filter.mp i
    obtain ⟨hr,lr⟩ := mem_filter.mp j
    have := (Nat.mem_primesLE.mp hq).2.eq_two_or_odd
    have := (Nat.mem_primesLE.mp hr).2.eq_two_or_odd
    change q/2 = r/2 at h
    omega
  have cover : Nat.primesLE (N^2) ⊆ range (2*N+1) ∪ S := by
    intro q h
    by_cases b : 2*N < q
    · exact mem_union_right _ (mem_filter.mpr ⟨h,b⟩)
    exact mem_union_left _ (mem_range.mpr (by omega))
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_range _).le inj))

/-- Chebyshev gives enough primes even after dropping all widths up to 2N. -/
theorem many_widths : ∀ᶠ N : ℕ in atTop,
    (2*(N:ℝ)+1) + 4*(N:ℝ)^2/(N:ℝ)^(27/200000:ℝ) <
      (Nat.primeCounting (N^2):ℝ) := by
  have lim := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 27/200000)).tendsto_div_nhds_zero
  have small := (lim.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (gt_mem_nhds (show (0:ℝ) < Real.log 2 / 16 by
      have := Real.log_pos (by norm_num : (1:ℝ) < 2)
      positivity))
  filter_upwards [small,eventually_ge_atTop (2:ℕ)] with N h hn
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ N := by linarith
  have np : (0:ℝ) < N := by linarith
  have lp := Real.log_pos (show (1:ℝ) < N by linarith)
  let t := (N:ℝ)^(27/200000:ℝ)
  have tp : 0 < t := by unfold t; positivity
  have ts : t ≤ N := by
    have := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (27/200000:ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  change Real.log (N:ℝ) / t < Real.log 2 / 16 at h
  have le := (Chebyshev.psi_ge (N^2)).trans (Chebyshev.psi_le_primeCounting_mul_log (N^2))
  rw [Nat.cast_pow, Real.log_pow] at le
  have corr : Real.log ((N:ℝ)^2 + 1) ≤ 4 * Real.log N := by
    calc
      _ ≤ Real.log (((N:ℝ)^2)^2) := by
        apply Real.log_le_log (by positivity)
        nlinarith [show 4 ≤ (N:ℝ)^2 by nlinarith]
      _ = _ := by rw [Real.log_pow, Real.log_pow]; norm_num; ring
  have overhead : 2*(N:ℝ)+3 ≤ 4*(N:ℝ)^2/t := by
    apply (le_div_iff₀ tp).mpr
    apply (mul_le_mul_of_nonneg_left ts (show (0:ℝ) ≤ 2*N+3 by positivity)).trans
    nlinarith
  have main : (8*(N:ℝ)^2/t)*(2*Real.log N) < (N:ℝ)^2*Real.log 2 := by
    calc
      _ = (N:ℝ)^2 * 16 * (Real.log N / t) := by ring
      _ < (N:ℝ)^2 * 16 * (Real.log 2 / 16) := mul_lt_mul_of_pos_left h (by positivity)
      _ = _ := by ring
  have top : 2*(N:ℝ)+1+4*(N:ℝ)^2/t + 2 ≤ 8*(N:ℝ)^2/t := by
    linarith [show 8*(N:ℝ)^2/t = 2*(4*(N:ℝ)^2/t) by ring]
  have lhs := (mul_le_mul_of_nonneg_right top (show (0:ℝ) ≤ 2*Real.log N by positivity)).trans_lt main
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 2*Real.log N by positivity)
  norm_num at le
  linarith

theorem infinite_of_sparse (v : Sparse) :
    {p : ℕ | SurroundingSquareGapPrime p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N,⟨⟨h,hi⟩,hn⟩,hb⟩ :=
    (((many_widths.and v).and (eventually_ge_atTop 2)).and (eventually_gt_atTop B)).exists
  rcases count_or_witness N hn with e | ⟨p,hp,hp'⟩
  · have bound : (Nat.primeCounting (N^2):ℝ) ≤ 2*(N:ℝ)+1+((vacant N).card:ℝ) := by
      exact_mod_cast e
    exact (h.not_ge (bound.trans (add_le_add_right hi _))).elim
  exact ⟨p,hp,hb.trans hp'⟩

end
end PrimeWidth
