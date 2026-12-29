import Conjectures.Goldbach.LocalLegendreLocalityGaussian

/-! A log-free kernel row bound from translated masses. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Spectral
namespace LocalLegendre.Locality
set_option maxHeartbeats 1300000


private theorem tail_sum (J : ℕ) : ∑ i ∈ range J, (1+(i:ℝ)^2)⁻¹ ≤ 4 := by
  let f (i : ℕ) : ℝ := 4/((i:ℝ)+1)
  have h (i : ℕ) (_ : i ∈ range J) : (1+(i:ℝ)^2)⁻¹ ≤ f i - f (i+1) := by
    unfold f
    push_cast
    field_simp
    nlinarith [sq_nonneg (2*(i:ℝ)-1)]
  apply (sum_le_sum h).trans
  rw [sum_range_sub']
  unfold f
  push_cast
  linarith [show 0 ≤ (4:ℝ)/((J:ℝ)+1) by positivity]

theorem row_bound (S : Finset ℂ) (m : ℂ → ℝ) {W B : ℝ} (wp : 0 < W)
    (b : 0 ≤ B) (hm : ∀ w ∈ S, 0 ≤ m w)
    (win : ∀ {u : ℝ} {R : Finset ℂ}, R ⊆ S →
      (∀ w ∈ R, u ≤ w.im ∧ w.im ≤ u + W) → ∑ w ∈ R, m w ≤ B)
    (z : ℂ) : ∑ w ∈ S, m w*kernel W z w ≤ 8*B := by
  let x (w : ℂ) := (z.im-w.im)/W
  let idx (w : ℂ) := ⌊|x w|⌋₊
  let J := S.sup idx + 1
  have hit (w : ℂ) (hw : w ∈ S) : idx w ∈ range J :=
    mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hw))
  rw [←sum_fiberwise_of_maps_to hit]
  have bin (i : ℕ) (_ : i ∈ range J) :
      ∑ w ∈ S with idx w = i, m w*kernel W z w ≤ 2*B*(1+(i:ℝ)^2)⁻¹ := by
    let R := S.filter (fun w => idx w = i)
    have loc (w : ℂ) (hw : w ∈ R) : (i:ℝ) ≤ |x w| ∧ |x w| < i+1 := by
      rw [←(mem_filter.mp hw).2]
      exact ⟨Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩
    have inc : R ⊆ S := filter_subset ..
    have mass : (∑ w ∈ R,m w) ≤ 2*B := by
      rw [←sum_filter_add_sum_filter_not R (fun w => 0 ≤ x w),two_mul]
      apply add_le_add
      · apply win (u:=z.im-((i:ℝ)+1)*W) ((filter_subset ..).trans inc)
        intro w hw
        obtain ⟨a,h⟩ := mem_filter.mp hw
        obtain ⟨l,r⟩ := loc w a
        rw [abs_of_nonneg h] at l r
        unfold x at l r
        constructor <;> linarith [(le_div_iff₀ wp).mp l,(div_lt_iff₀ wp).mp r]
      · apply win (u:=z.im+(i:ℝ)*W) ((filter_subset ..).trans inc)
        intro w hw
        obtain ⟨a,h⟩ := mem_filter.mp hw
        obtain ⟨l,r⟩ := loc w a
        rw [abs_of_nonpos (le_of_not_ge h)] at l r
        unfold x at l r
        rw [←neg_div] at l r
        constructor <;> linarith [(le_div_iff₀ wp).mp l,(div_lt_iff₀ wp).mp r]
    apply le_trans _ (mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ (1+(i:ℝ)^2)⁻¹))
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro w hw
    apply mul_le_mul_of_nonneg_left _ (hm w (inc hw))
    have p := pow_le_pow_left₀ (Nat.cast_nonneg _) (loc w hw).1 2
    rw [sq_abs] at p
    change (1+(x w)^2)⁻¹ ≤ _
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  apply (sum_le_sum bin).trans
  rw [←Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (tail_sum J) b]

#print axioms row_bound
end LocalLegendre.Locality
