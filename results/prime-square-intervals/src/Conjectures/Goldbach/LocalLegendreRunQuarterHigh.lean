import Conjectures.Goldbach.LocalLegendreLocalityBasics
import Conjectures.Goldbach.LocalLegendreRunQuarterBand

/-! Bound the total multiplicity in the integral alternative before any subdivision into cells. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunQuarter
set_option maxHeartbeats 2500000

open LocalLegendre.Spectral LocalLegendre.SplitLine
open LocalLegendre.Locality (pos_e small_e price pay census_at)


theorem high :
    ∀ᶠ N : ℝ in atTop, ∀ {T : ℕ} {d : ℝ} {S : Finset ℂ}, Scales N T →
      0 ≤ d → d ≤ 1-(59/100:ℝ) → S ⊆ Spectral.box N Locality.e → (∀ z ∈ S, 1-z.re ≤ d) →
      (∀ z ∈ S, (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
      (∀ z ∈ S, ¬ difficult T z) →
      mass S ≤ N^(2*Locality.e+(1994/1000:ℝ)*d) := by
  obtain ⟨D,hD,band⟩ := slab_band
  obtain ⟨M,mh⟩ := eventually_atTop.1 band
  filter_upwards [price,pay 9 hD,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<741/1000)).eventually_ge_atTop (M:ℝ)]
    with N price' pay' lim T d S sc hd hu sub near heights quiet
  have t := (width_one sc.base).trans sc.lo
  have np := zero_lt_one.trans_le sc.base
  have h := mh T (Nat.cast_le.mp (show (M:ℝ) ≤ T from lim.trans sc.lo))
    sc (show 1-d ∈ Set.Icc (59/100:ℝ) 1 by constructor <;> linarith) S
    (fun z hz => by
      obtain ⟨a,_,b,_⟩ := mem_nontrivialZerosUpTo.mp (sub hz)
      exact ⟨a,by linarith [near z hz],b,heights z hz⟩) quiet
  rw [sub_sub_cancel] at h
  have cnt := h.trans (mul_le_mul_of_nonneg_right (pay' t sc.hi) (by positivity))
  have each (z : ℂ) (hz : z ∈ S) : (zeroMultiplicity z:ℝ) ≤ N^Locality.e := by
    obtain ⟨a,b,c,f⟩ := mem_nontrivialZerosUpTo.mp (sub hz)
    have one : ({z}:Finset ℂ) ⊆ nontrivialZerosUpTo |z.im| := by
      exact singleton_subset_iff.mpr (mem_nontrivialZerosUpTo.mpr ⟨a,b,c,le_rfl⟩)
    have r := price' (abs_nonneg z.im) le_rfl f one (by simp)
    simpa [mass] using r
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right cnt (by positivity : 0 ≤ N^Locality.e)).trans_eq
  rw [←Real.rpow_add np,←Real.rpow_add np]
  congr 1
  ring

#print axioms high
end LocalLegendre.RunQuarter
