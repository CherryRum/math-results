import Conjectures.Goldbach.LocalLegendreLocalityBasics

/-! Global half of the split weight. The central cut supplies an absolute power saving. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.Locality
set_option maxHeartbeats 1300000

open LocalLegendre.Spectral LocalLegendre.SplitLine


open private exponential_bound from Conjectures.Goldbach.LocalLegendreSpectralSplit

def wt (N a : ℝ) (z : ℂ) : ℝ :=
  (zeroMultiplicity z:ℝ) * N^(a*(z.re-1))

theorem wt_nonneg {N : ℝ} (n : 0 ≤ N) (a : ℝ) (z : ℂ) : 0 ≤ wt N a z := by
  unfold wt
  positivity

theorem total_mass :
    ∀ᶠ N : ℝ in atTop, (∑ z ∈ central N e, wt N (1203/500) z) ≤ N^(-(13/20000:ℝ)) := by
  let a : ℝ := 481/200
  let u : ℝ := 1/1000
  have hp : 0 < 1-exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hv := swallow 0 (by positivity : 0 < exp (a/u)/(1-exp (-1)))
    (by norm_num : (0:ℝ)<1/20000)
  filter_upwards [census_at,hv,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < 1+e by linarith [pos_e])).eventually_ge_atTop 2] with N c h n t
  have np : 0 < N := by linarith
  have lp := Real.log_pos n
  let D := N^(-(7/10000:ℝ))
  have strip (z : ℂ) (hz : z ∈ central N e) : z.re ≤ 1 :=
    (mem_nontrivialZerosUpTo.mp (mem_filter.mp hz).1).2.2.1.le
  have gap (z : ℂ) (hz : z ∈ central N e) : 0 ≤ u*log N*(1-z.re) :=
    mul_nonneg (by unfold u; positivity) (sub_nonneg.mpr (strip z hz))
  have cnt (d : ℝ) (hd : 0≤d) : census (central N e) d ≤ D*N^(a*d) := by
    let S := (central N e).filter (fun z => 1-z.re≤d)
    change mass S ≤ _
    rcases S.eq_empty_or_nonempty with r|⟨z,hz⟩
    · rw [r,mass,sum_empty]
      unfold D
      positivity
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    have lb := lt_of_not_ge (mem_filter.mp hz).2
    have ss : S ⊆ Spectral.box N e := fun _ hw => (mem_filter.mp (mem_filter.mp hw).1).1
    apply (c t le_rfl hd ss (fun w hw => (mem_filter.mp hw).2)).trans
    unfold D
    rw [←Real.rpow_add np]
    apply Real.rpow_le_rpow_of_exponent_le n.le
    unfold Amplify.edge e at lb
    unfold a e
    linarith
  have hh := exponential_bound _ n (by unfold D; positivity : 0 < D)
    (by unfold a; norm_num : 0≤a) (by unfold u; norm_num : 0<u) (le_refl (0:ℝ)) strip gap cnt
  rw [show a+u*(1+0)=1203/500 by unfold a u; norm_num,neg_zero,zero_mul,Real.exp_zero,mul_one] at hh
  rw [pow_zero,mul_one] at h
  apply hh.trans
  rw [mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left h (by unfold D; positivity : 0 ≤ D)).trans_eq
  unfold D
  rw [← Real.rpow_add np]
  norm_num

#print axioms total_mass
end LocalLegendre.Locality
