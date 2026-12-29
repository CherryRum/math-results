import Conjectures.Goldbach.LocalLegendreSpectralBudget

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

/-- Each test may choose its own two real endpoints, after seeing the primes. -/
def irregular (s : ℕ → ℝ) (M : ℕ) (d : ℝ) : Finset ℕ :=
  (range M).filter fun i => ∃ x y : ℝ, s i ≤ x ∧ x ≤ y ∧ y ≤ s (i+1) ∧
    d < discrepancy x y

theorem partition_bound {α : ℝ} (ha : 0 < α) (hu : α < 5/6) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (M : ℕ) (s : ℕ → ℝ) (d : ℝ), (M:ℝ) ≤ X^α →
      Monotone s → X ≤ s 0 → s M ≤ 4*X →
      (log X)^k * (irregular s M d).card * d ≤ X := by
  let τ := (α/2 + 5/12)/2
  have ht : 0<τ := by unfold τ; linarith
  have ht' : τ < 5/12 := by unfold τ; linarith
  have hm : α < 2*τ := by unfold τ; linarith
  filter_upwards [budget_bound ht ht' (k+1),remainder_bound ht ht' hm (k+1),
    eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 4]
    with X hb hr hX hl
  intro M s d hM hs h0 h1
  let T := height τ X
  let B := (log X)^(k+1)
  let W (i : ℕ) := B * budget X T (s i)
  let E := X / X^α
  let cost (i : ℕ) := W (i+1) - W i + 2*E
  have xp : 0<X := by linarith
  have lp : 0<log X := by linarith
  have bp : 0<B := by unfold B; positivity
  have ep : 0<E := by unfold E; positivity
  have lo (i : ℕ) : X ≤ s i := h0.trans (hs (Nat.zero_le _))
  have em (x : ℝ) (hx : X ≤ x) (hx' : x ≤ 4*X) : B * ‖remZ X T x‖ ≤ E := by
    apply (le_div_iff₀ (by positivity : 0 < X^α)).mpr
    rw [mul_right_comm]
    exact hr x ⟨hx,hx'⟩
  have wm : Monotone W := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left
      (budget_mono xp (xp.trans_le (lo i)) (hs hij) T) bp.le
  have cp (i : ℕ) : 0 ≤ cost i :=
    add_nonneg (sub_nonneg.mpr (wm (Nat.le_succ _))) (by positivity)
  have pay (i : ℕ) (hi : i ∈ irregular s M d) : B*d ≤ cost i := by
    obtain ⟨hi,x,y,hx,hxy,hy,hd⟩ := mem_filter.mp hi
    have hx0 := (lo i).trans hx
    have hy1 := hy.trans ((hs (Nat.succ_le_of_lt (mem_range.mp hi))).trans h1)
    have v := variation xp (xp.trans_le hx0) hxy T
    have hleft := budget_mono xp (xp.trans_le (lo i)) hx T
    have hright := budget_mono xp (xp.trans_le (hx0.trans hxy)) hy T
    have hv : d ≤ budget X T (s (i+1))-budget X T (s i) + ‖remZ X T y‖ + ‖remZ X T x‖ := by
      linarith only [hd,v,hleft,hright]
    unfold cost W
    linarith only [mul_le_mul_of_nonneg_left hv bp.le,
      em x hx0 (hxy.trans hy1),em y (hx0.trans hxy) hy1]
  have total : ∑ i ∈ range M, cost i ≤ 4*X := by
    unfold cost
    rw [sum_add_distrib,sum_range_sub,sum_const,nsmul_eq_mul,card_range]
    have hw : W M - W 0 ≤ 2*X := by
      have hh := budget_mono xp xp h0 T
      have hh' := budget_mono xp (xp.trans_le (lo M)) h1 T
      unfold W
      change B*(budget X T (4*X)-budget X T X) ≤ _ at hb
      linarith only [hb,mul_le_mul_of_nonneg_left hh bp.le,mul_le_mul_of_nonneg_left hh' bp.le]
    have he : (M:ℝ)*E ≤ X := by
      apply (mul_le_mul_of_nonneg_right hM ep.le).trans_eq
      unfold E
      field_simp
    linarith
  have paid : ∑ _i ∈ irregular s M d, B*d ≤ 4*X :=
    (sum_le_sum pay).trans ((sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun i _ _ => cp i)).trans total)
  rw [sum_const,nsmul_eq_mul] at paid
  dsimp only [B] at paid
  rw [pow_succ] at paid
  apply le_of_mul_le_mul_left _ lp
  linarith only [paid,mul_le_mul_of_nonneg_right hl xp.le]

end LocalLegendre.Spectral
