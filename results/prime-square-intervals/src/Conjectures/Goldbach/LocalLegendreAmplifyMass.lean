import Conjectures.Goldbach.LocalLegendreAmplifyProfile

/-! Apply the exponential summation argument of SpectralSplit to the
moving cut just to the right of 5/6. -/

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Amplify
set_option maxHeartbeats 900000
open Real

open LocalLegendre.Spectral

open private exponential_bound from Conjectures.Goldbach.LocalLegendreSpectralSplit

theorem central_mass {e : ℝ} (he : 0<e) (he' : e ≤ 1/10000) :
    ∃ j : ℕ, ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℝ in atTop,
      (∑ z ∈ central N e,(zeroMultiplicity z:ℝ)*((N^2)^2)^(z.re-1)) ≤
        C*(log N)^j*N^(-saving e) := by
  obtain ⟨j,C,hC,H⟩ := refined_profiles he he'
  have hp : 0 < 1-exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨j,C*exp ((4-e)/e)/(1-exp (-1)),by positivity,?_⟩
  filter_upwards [H,eventually_gt_atTop (1:ℝ)] with N c hn
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  let D := C*(log N)^j*N^(-saving e)
  have strip (z : ℂ) (hz : z ∈ central N e) : z.re ≤ 1 :=
    (mem_nontrivialZerosUpTo.mp (mem_filter.mp hz).1).2.2.1.le
  have gap (z : ℂ) (hz : z ∈ central N e) : 0 ≤ e*log N*(1-z.re) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (strip z hz))
  have cnt (d : ℝ) (hd : 0≤d) : census (central N e) d ≤ D*N^((4-e)*d) := by
    apply (c d hd).2.trans_eq
    unfold D
    rw [mul_assoc (C*_ : ℝ),←Real.rpow_add np,sub_eq_neg_add]
  have h := exponential_bound _ hn (by unfold D; positivity : 0<D)
    (by linarith : 0≤4-e) he (le_refl (0:ℝ)) strip gap cnt
  apply le_trans _ (h.trans_eq ?_)
  · apply le_of_eq
    apply sum_congr rfl
    intro z _
    rw [←Real.rpow_natCast_mul (sq_nonneg N),←Real.rpow_natCast_mul np.le]
    congr 2
    norm_num
    ring
  · unfold D
    rw [neg_zero,zero_mul,Real.exp_zero]
    ring


theorem outer_mass {e : ℝ} (he : 0<e) (he' : e ≤ 1/10000) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, (log N)^k *
      (∑ z ∈ outer N e,(zeroMultiplicity z:ℝ)*(N^2)^(z.re-1)) ≤ 1 := by
  obtain ⟨j,C,hC,H⟩ := refined_profiles he he'
  let A := (2-e)/(e/2)
  let K := C*exp A/(1-exp (-1))
  have hp : 0 < 1-exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  filter_upwards [H,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop K,
    growing_gap he (by linarith) (k+(j+1))] with N c hn hL gap
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  have strip (z : ℂ) (hz : z ∈ outer N e) : z.re ≤ 1 :=
    (mem_nontrivialZerosUpTo.mp (mem_filter.mp hz).1).2.2.1.le
  have h := exponential_bound (outer N e) hn
    (by positivity : 0<C*(log N)^j) (by linarith : 0≤2-e) (by positivity : 0<e/2)
    zero_le_one strip (fun z hz => gap z (mem_filter.mp hz).1) (fun d hd => (c d hd).1)
  have eq : (∑ z ∈ outer N e,(zeroMultiplicity z:ℝ)*(N^2)^(z.re-1)) =
      ∑ z ∈ outer N e,(zeroMultiplicity z:ℝ)*N^((2-e+e/2*(1+1))*(z.re-1)) := by
    apply sum_congr rfl
    intro z _
    rw [←Real.rpow_natCast_mul np.le]
    congr 2
    norm_num
  rw [eq]
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg lp.le k)).trans
  have heq : exp (-1 * (↑(k+(j+1):ℕ)*log (log N))) = ((log N)^(k+(j+1)))⁻¹ := by
    rw [neg_one_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log lp]
  rw [heq]
  change (log N)^k*(C*(log N)^j*exp A/(1-exp (-1))*_) ≤ _
  calc
    _ = K/log N := by unfold K; rw [pow_add,pow_succ]; field_simp
    _ ≤ 1 := (div_le_one lp).mpr hL

#print axioms central_mass
#print axioms outer_mass

end LocalLegendre.Amplify
