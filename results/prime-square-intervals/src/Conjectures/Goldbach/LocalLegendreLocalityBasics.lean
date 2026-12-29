import Conjectures.Goldbach.LocalLegendreLocalityScale
import Conjectures.Goldbach.LocalLegendreAmplifyMass
import Conjectures.Goldbach.LocalLegendreTripleArcSlab

/-! Uniform log losses and a census that includes zero multiplicities. -/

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


theorem pos_e : 0 < e := by unfold e; norm_num
theorem small_e : e ≤ 1/10000 := by unfold e; norm_num

theorem pay (k : ℕ) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ N : ℝ in atTop, ∀ {T : ℝ}, 1 ≤ T → T ≤ N^(1+e) →
      C*(1+log T)^k ≤ N^e := by
  filter_upwards [swallow k (show 0 < C*3^k by positivity) pos_e,
    tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ)] with N h l n T t u
  have b := Real.log_le_log (by linarith : 0<T) u
  rw [Real.log_rpow (by linarith : 0<N)] at b
  have ll : 1+log T ≤ 3*log N := by unfold e at b; linarith
  have := Real.log_nonneg t
  apply le_trans _ h
  rw [mul_assoc C,←mul_pow]
  gcongr

theorem price :
    ∀ᶠ N : ℝ in atTop, ∀ {L H : ℝ} {S : Finset ℂ},
    0 ≤ L → L ≤ H → H ≤ N^(1+e) → S ⊆ nontrivialZerosUpTo H → (∀ z ∈ S, L ≤ |z.im|) →
      mass S ≤ (H-L+1)*N^e := by
  obtain ⟨C,c,h⟩ := Triple.Arc.slab_mass
  filter_upwards [pay 1 (show 0 < 2*C by positivity),eventually_ge_atTop (1:ℝ)] with N p n L H S l r u sub tall
  have a := Real.one_le_rpow n (show 0 ≤ 1+e by linarith [pos_e])
  have q := p a le_rfl
  rw [pow_one] at q
  have ll := Real.log_le_log (by linarith) (show H+2 ≤ 3*N^(1+e) by linarith)
  rw [Real.log_mul (by norm_num) (by linarith : N^(1+e) ≠ 0)] at ll
  have b : log (H+2) ≤ 2*(1+log (N^(1+e))) := by
    linarith [Real.log_nonneg a,Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
  apply (h l r sub tall).trans
  rw [mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left b c.le]) (by linarith)

theorem census_at :
    ∀ᶠ N : ℝ in atTop, ∀ {p d : ℝ} {S : Finset ℂ}, 2 ≤ N^p → p ≤ 1+e → 0 ≤ d →
     S ⊆ nontrivialZerosUpTo (N^p) → (∀ z ∈ S, 1-z.re ≤ d) →
     mass S ≤ N^(e+p*(12/5*d)) := by
  obtain ⟨B,hB,H⟩ := huxley_symmetric_zero_density
  filter_upwards [pay 23 hB,eventually_gt_atTop (1:ℝ)] with N pay' n p d S hp u hd sub near
  have np : 0<N := by linarith
  have c := pay' (show 1 ≤ N^p by linarith) (Real.rpow_le_rpow_of_exponent_le n.le u)
  have cnt := H hp (show 1-d ≤ 1 by linarith)
  rw [sub_sub_cancel,←Real.rpow_mul np.le] at cnt
  have hs : S ⊆ (nontrivialZerosUpTo (N^p)).filter (fun z => 1-d ≤ z.re) :=
    fun z hz => mem_filter.mpr ⟨sub hz,by linarith [near z hz]⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)).trans
  rw [Real.rpow_add np]
  exact cnt.trans (mul_le_mul_of_nonneg_right c (by positivity))

#print axioms pay
#print axioms price
#print axioms census_at
end LocalLegendre.Locality
