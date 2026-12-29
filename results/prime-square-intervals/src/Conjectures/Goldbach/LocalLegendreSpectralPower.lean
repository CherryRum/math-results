import Conjectures.Goldbach.LocalLegendreSpectralCost
import Conjectures.Goldbach.LocalLegendreSpectralPacking

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

theorem scaled_errors {e : ℝ} (he : 0<e) (he' : e ≤ 1/100) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ x ∈ Set.Icc (N^2) (4*N^2),
      (log N)^k * ‖remZ (N^2) (N^(1+e)) x‖ ≤ N/N^(e/2) := by
  let τ := (1+e)/4
  let α := (1+e/2)/2
  have ht : 0<τ := by unfold τ; linarith
  have ht' : τ<5/12 := by unfold τ; linarith
  have ha : α < 2*τ := by unfold α τ; linarith
  filter_upwards [(tendsto_pow_atTop (by decide : 2≠(0:ℕ))).eventually
    (remainder_bound ht ht' ha k),eventually_gt_atTop (1:ℝ)] with N H hn
  intro x hx
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  have h := H x hx
  have hT : height τ (N^2) = N^(1+e) := by
    rw [height_eq _ (by positivity),←Real.rpow_natCast_mul np.le]
    congr 1
    unfold τ
    norm_num
    ring
  have hX : (N^2)^α = N*N^(e/2) := by
    rw [←Real.rpow_natCast_mul np.le,show (↑(2:ℕ):ℝ)*α = 1+e/2 by unfold α; norm_num; ring,
      Real.rpow_add np,Real.rpow_one]
  rw [hT,hX] at h
  have hl := Real.log_le_log np (show N≤N^2 by nlinarith)
  apply (le_div_iff₀ (by positivity : 0<N^(e/2))).mpr
  apply le_of_mul_le_mul_left _ np
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lp.le hl k)
    (by positivity : 0 ≤ N*N^(e/2)*‖remZ (N^2) (N^(1+e)) x‖)
  linarith only [h,hh]

/-- The exceptional set is polynomially small even when each row can be
tested by a list of up to N^(e/2) freely chosen disjoint subintervals. -/
theorem power_packing {e : ℝ} (he : 0<e) (he' : e ≤ 1/100) (b : ℕ) :
    ∀ᶠ N : ℕ in atTop, ((overloaded N b (e/2)).card:ℝ) ≤ (N:ℝ)^(5/6+5*e) := by
  let k := b+1
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [gn.eventually (budget_by_cost he he' k),
    gn.eventually (cost_total he he' k),gn.eventually (scaled_errors he he' k),
    (Real.tendsto_log_atTop.comp gn).eventually_ge_atTop 16,eventually_gt_atTop (1:ℕ)]
    with N H total rem hl hn
  have h1 : 1 < (N:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans h1
  have lp := Real.log_pos h1
  change 16 ≤ log N at hl
  let W (i : ℕ) := energyCost N e k (edge N i)
  have hw : Monotone W := by
    intro i j hij
    exact cost_mono h1 (by unfold edge; positivity) (edge_mono N hij) _ _
  have pay (i : ℕ) (hi : i ∈ overloaded N b (e/2)) : (N:ℝ) ≤ W (i+1)-W i := by
    have ha := mem_range.mp (mem_filter.mp hi).1
    have h0 : (N:ℝ)^2 ≤ edge N i :=
      (show (N:ℝ)^2 ≤ edge N 0 by simp [edge]).trans (edge_mono N (Nat.zero_le _))
    have h2 : edge N (i+1) ≤ 4*(N:ℝ)^2 := by
      apply (edge_mono N (Nat.succ_le_of_lt ha)).trans
      unfold edge
      linarith
    have hl' : edge N (i+1)-edge N i ≤ 5*(N:ℝ) := by
      have hx : (i:ℝ)<N := by exact_mod_cast ha
      unfold edge
      push_cast
      linarith
    have hb := H _ _ h0 (edge_mono N (Nat.le_succ _)) h2
    have hc := pack_charge np (pow_pos lp k)
      (by positivity : 0<(N:ℝ)/(N:ℝ)^(e/2)) rem hi
    rw [show (log N)^k*((N:ℝ)/(log N)^b) = N*log N by
      unfold k; rw [pow_succ]; field_simp,
      show 2*(N:ℝ)^(e/2)*((N:ℝ)/(N:ℝ)^(e/2)) = 2*N by field_simp] at hc
    unfold W
    linarith only [np,hl',hb,hc,mul_le_mul_of_nonneg_left hl np.le]
  have sum : ∑ _i ∈ overloaded N b (e/2), (N:ℝ) ≤ ∑ i ∈ range N,(W (i+1)-W i) := by
    apply (sum_le_sum pay).trans
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => sub_nonneg.mpr (hw (Nat.le_succ _)))
  rw [sum_const,nsmul_eq_mul,sum_range_sub] at sum
  unfold W at sum
  rw [show edge N 0 = (N:ℝ)^2 by simp [edge],
    show edge N N = 4*(N:ℝ)^2 by unfold edge; ring,mul_comm _ (N:ℝ)] at sum
  exact le_of_mul_le_mul_left (sum.trans total) np

#print axioms power_packing

end LocalLegendre.Spectral
