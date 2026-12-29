import RunNoriShell
import Mathlib.NumberTheory.Bertrand

/-! Split at a fixed fraction of X. Bertrand includes any boundary-crossing gap
in a slightly larger multiplicative range. -/
noncomputable section
namespace LocalLegendre.RunNori
open Finset Filter MeasureTheory PrimeGaps
open scoped Topology Classical ContDiff ComplexConjugate Real ArithmeticFunction
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {m : ℝ → ℂ} {T D E c h : ℝ} {S : Finset ℕ} {b x : ℕ → ℝ}
open PrimeGaps.PositiveSide
variable {k : ℝ → ℂ}
open Wings Real
variable {r n H M N : ℕ} {δ ε : ℝ}
variable {B : ℝ}
variable {G : ℝ} {s : ℕ}
open RunClove RunThyme
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}
variable (F : ℕ → ContDiffBump (0:ℝ))
variable {L w : ℕ → ℝ}
variable {len : ℕ → ℕ}
variable {C : ℝ}
open RunTulsi
variable {P Q X i j : ℕ} {q : ℕ → ℕ} {A R Y : ℝ}
variable {α ξ : ℝ} {J : ℕ}
variable {η Z : ℝ}
variable {Y₀ : ℕ} {t : ℝ}

def intervals (X : ℕ) (q : ℕ → ℕ) (S : Finset ℕ) :=
  (∀ i ∈ S, 0 < i ∧ i < q i ∧ q i ≤ X) ∧
  (∀ i ∈ S, ∀ j ∈ S, i < j → q i ≤ j) ∧ emptyInside S q

theorem trivial_bound (g : intervals X q S) :
    ∑ i ∈ S, sqLen i (q i) ≤ (X:ℝ)^3 := by
  have f : S ⊆ range X := fun i l => mem_range.mpr ((g.1 i l).2.1.trans_le (g.1 i l).2.2)
  have a : S.card ≤ X := (card_le_card f).trans_eq (card_range X)
  have b (i) (l : i ∈ S) : sqLen i (q i) ≤ (X:ℝ)^2 := by
    obtain ⟨_,k,u⟩ := g.1 i l
    exact pow_le_pow_left₀ (sub_nonneg.mpr (Nat.cast_le.mpr k.le))
      ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr u)) _
  refine (sum_le_sum b).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) (sq_nonneg _)).trans_eq (by ring)

theorem double (g : intervals X q S) (v : i ∈ S) : q i ≤ 2*i := by
  obtain ⟨p,w,a,b⟩ := Nat.exists_prime_lt_and_le_two_mul i (g.1 i v).1.ne'
  exact le_of_not_gt fun n => g.2.2 i v p a (b.trans_lt n) w

def splitAt (X : ℕ) (t : ℝ) := ⌊t*X⌋₊

theorem low (g : intervals X q S) (Y₀ : ℕ) :
    intervals Y₀ q (S.filter fun i => q i ≤ Y₀) := by
  have h := filter_subset (fun i => q i ≤ Y₀) S
  exact ⟨fun i k => ⟨(g.1 i (h k)).1,(g.1 i (h k)).2.1,(mem_filter.mp k).2⟩,
    fun i l j v => g.2.1 i (h l) j (h v),fun i k => g.2.2 i (h k)⟩

theorem high (g : intervals X q S) (p : 0 < t) :
    shell X (2/t) q (S.filter fun i => ¬ q i ≤ splitAt X t) ∧
    emptyInside (S.filter fun i => ¬ q i ≤ splitAt X t) q := by
  have h := filter_subset (fun i => ¬ q i ≤ splitAt X t) S
  refine ⟨⟨?_,fun i l j v => g.2.1 i (h l) j (h v)⟩,fun i k => g.2.2 i (h k)⟩
  intro i k
  obtain ⟨a,b,c⟩ := g.1 i (h k)
  have w : t*X < (q i:ℝ) := lt_of_not_ge (fun m => (mem_filter.mp k).2 (Nat.le_floor m))
  have d : (q i:ℝ) ≤ 2*i := by exact_mod_cast double g (h k)
  refine ⟨a,b,c,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  linarith only [w,d]

theorem lower_cost (u : 0 ≤ t) (v : t < 1) (p : 0 < X) :
    splitAt X t < X ∧ (splitAt X t:ℝ)*(log (splitAt X t))^3 ≤ t*X*(log X)^3 := by
  have c : 0 < (X:ℝ) := by exact_mod_cast p
  have f : (splitAt X t:ℝ) ≤ t*X := Nat.floor_le (by positivity)
  have r := f.trans_lt (mul_lt_of_lt_one_left c v)
  refine ⟨Nat.cast_lt.mp r,mul_le_mul f (pow_le_pow_left₀ (log_natCast_nonneg _) ?_ _)
    (pow_nonneg (log_natCast_nonneg _) _) (by positivity)⟩
  by_cases y : splitAt X t = 0
  · rw [y,Nat.cast_zero,log_zero];exact log_natCast_nonneg _
  exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero y)) r.le

#print axioms trivial_bound
#print axioms double
#print axioms low
#print axioms high
#print axioms lower_cost
end LocalLegendre.RunNori
