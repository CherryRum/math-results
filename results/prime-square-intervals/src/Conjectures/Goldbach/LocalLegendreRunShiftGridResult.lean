import Conjectures.Goldbach.LocalLegendreRunShiftGridShort
import Conjectures.Goldbach.LocalLegendreRunShiftGridRectangle

/-! The narrow length strip: either the required local-times-global count already holds or an explicit finite product correlation is large. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunShiftGrid
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

open RunQuarter (Scales smallX limit)
open Locality (pay)
variable {N a d u H : ℝ} {T i : ℕ}


open private unit_interval_zero_count from AnalyticNumberTheory.PrimeDistribution.HuxleyDensity

theorem alternative :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d u : ℝ} {S Z : Finset ℂ},
    Regime N T i a → d ∈ Set.Icc (16/100:ℝ) (41/100) →
    (∀ z ∈ Z, riemannZeta z=0 ∧ 1-d ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ z ∈ Z, peak T i z) →
    S ⊆ Z → (∀ z ∈ S, u ≤ z.im ∧ z.im ≤ u+span N) →
    (S.card:ℝ)*Z.card ≤ N^(399/100*d+Locality.e) ∨
      ∃ v ∈ Set.Icc (T:ℝ) (2*T), obstruction N a v T i := by
  obtain ⟨K,hK,k⟩ := unit_interval_zero_count
  filter_upwards [short hK,full hK] with N step whole T i a d u S Z r dep box peaks sub win
  have n := r.scales.base
  have p := zero_lt_one.trans_le n
  have t : 1 ≤ T := by exact_mod_cast (RunQuarter.width_one n).trans r.scales.lo
  have unit := k t (by linarith [dep.2] : 1/2 ≤ 1-d) Z box
  have f := whole r dep (fun z j => (box z j).2) unit peaks
  rcases S.eq_empty_or_nonempty with e|⟨y,j⟩
  · left
    rw [e,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have v (z : ℂ) (j : z ∈ S) :
      |z.re| ≤ 1 ∧ 1-d ≤ z.re ∧ max u (T:ℝ) ≤ z.im ∧ z.im ≤ max u (T:ℝ)+span N := by
    obtain ⟨_,l,h,g,_⟩ := box z (sub j)
    exact ⟨abs_le.mpr ⟨by linarith [dep.2],h.le⟩,l,max_le (win z j).1 g,
      (win z j).2.trans (add_le_add_left (le_max_left ..) _)⟩
  have c := step r v (fun w => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (unit w))
    (fun z m => peaks z (sub m))
  rcases c with b|b
  · left
    apply (mul_le_mul b f (Nat.cast_nonneg _) (by positivity)).trans
    rw [←Real.rpow_add p,←add_assoc]
    exact Real.rpow_le_rpow_of_exponent_le n (add_le_add_left (saving r.lo r.hi dep) _)
  exact Or.inr ⟨max u T, ⟨le_max_right ..,(v y j).2.2.1.trans (box y (sub j)).2.2.2.2⟩,b⟩

#print axioms alternative
end LocalLegendre.RunShiftGrid
