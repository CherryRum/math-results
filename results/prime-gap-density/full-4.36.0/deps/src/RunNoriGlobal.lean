import RunNoriSplit

/-! Global moment for every disjoint family of open intervals without primes. -/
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

theorem all_x (hr : RealWeil) (r : 7/12 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, ∀ (S : Finset ℕ) (q : ℕ → ℕ), intervals X q S →
      ∑ i ∈ S, sqLen i (q i) ≤ B*X*(log X)^3+C := by
  let A := (7/12+B)/2
  have a : 7/12 < A := by unfold A;linarith
  have b : 0 < B := by linarith
  let t := (B-A)/B
  have v : 0 < t := div_pos (by unfold A;linarith) b
  have u : t < 1 := (div_lt_one b).mpr (by linarith)
  obtain ⟨N,g⟩ := eventually_atTop.mp ((shell_bound hr (by positivity : 0 < 2/t) a).and
    (eventually_gt_atTop 0))
  refine ⟨(N:ℝ)^3,by positivity,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro S q y
    by_cases c : N ≤ X
    · obtain ⟨k,p⟩ := g X c
      obtain ⟨l,m⟩ := lower_cost v.le u p
      obtain ⟨z,w⟩ := high y v
      have j := k _ _ z w
      have f := ih _ l _ _ (low y (splitAt X t))
      have h : B*t + A = B := by unfold t;field_simp;ring
      rw [← sum_filter_add_sum_filter_not S (fun i => q i ≤ splitAt X t)]
      linarith only [j,f,mul_le_mul_of_nonneg_left m b.le,
        congrArg (fun r => r*(X:ℝ)*(log X)^3) h]
    have h : (X:ℝ) ≤ N := Nat.cast_le.mpr (le_of_not_ge c)
    have e := log_natCast_nonneg X
    exact (trivial_bound y).trans (le_add_of_nonneg_of_le (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h 3))

theorem global_bound (hr : RealWeil) (r : 7/12 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (q : ℕ → ℕ), intervals X q S →
      ∑ i ∈ S, sqLen i (q i) < B*X*(log X)^3 := by
  let A := (7/12+B)/2
  have a : 7/12 < A := by unfold A;linarith
  have b : 0 < B-A := by unfold A;linarith
  obtain ⟨C,_,w⟩ := all_x hr a
  have y := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [y.eventually_gt_atTop (C/(B-A)),(tendsto_log_atTop.comp y).eventually_ge_atTop 1]
    with X f h S q v
  change 1 ≤ log X at h
  have z := pow_le_pow_left₀ zero_le_one h 3
  rw [one_pow] at z
  linarith only [w X S q v,(div_lt_iff₀ b).mp f,
    mul_le_mul_of_nonneg_left z (show 0 ≤ (B-A)*X by positivity)]

#print axioms all_x
#print axioms global_bound
end LocalLegendre.RunNori
