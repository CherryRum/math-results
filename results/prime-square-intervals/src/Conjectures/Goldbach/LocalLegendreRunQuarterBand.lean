import Conjectures.Goldbach.LocalLegendreRunQuarterTail
import Conjectures.Goldbach.LocalLegendreRunTandemDyadic
import Conjectures.Goldbach.LocalLegendreHybridBand

/-! Below the detector threshold on every block, charge the whole set to the integral alternative. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunQuarter
set_option maxHeartbeats 2500000

open private unit_interval_zero_count from AnalyticNumberTheory.PrimeDistribution.HuxleyDensity

open LocalLegendre.RunCrossing (testIntegral)

def smallX (T : ℕ) := ⌊(T:ℝ)^(1/10000:ℝ)⌋₊
def limit (T : ℕ) := (T:ℝ)^(51/100:ℝ)
def difficult (T : ℕ) (z : ℂ) :=
  ∃ i ∈ Ingham.blocks (smallX T) ⌊limit T⌋₊,
    1/(64*(1+Real.log T)) ≤ ‖dirichletPoly
      (Ingham.blockCoeff (inghamRieszCoeff (smallX T) (limit T)) (smallX T) ⌊limit T⌋₊ i)
        (2*2^i) z‖

theorem slab_band :
    ∃ D > (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ {σ N : ℝ}, Scales N T → σ ∈ Set.Icc (59/100:ℝ) 1 →
    ∀ S : Finset ℂ,
      (∀ z∈S, riemannZeta z=0 ∧ σ≤z.re ∧ z.re<1 ∧ (T:ℝ)≤z.im ∧ z.im≤2*T) →
      (∀ z ∈ S, ¬ difficult T z) →
      (S.card:ℝ) ≤ D*(1+Real.log T)^9*N^((1994/1000:ℝ)*(1-σ)) := by
  obtain ⟨A,hA,hdetect⟩ := huxley_zero_detector
  obtain ⟨K,hK,hunit⟩ := unit_interval_zero_count
  obtain ⟨B,hB,hII⟩ := integral_count hA hK
  refine ⟨B,hB,?_⟩
  have hlog : ∀ᶠ T : ℕ in atTop, 20 ≤ Real.log T :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have pos : (0:ℝ) < 1/10000 := by norm_num
  have gt := (tendsto_rpow_atTop pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hdetect,hlog,eventually_ge_atTop 16,gt.eventually_ge_atTop 16]
    with T hd hlog hT hxc σ N scales hσ S hS quiet
  change 16 ≤ (T:ℝ)^(1/10000:ℝ) at hxc
  have ht : 1 ≤ T := by omega
  have t : (1:ℝ) ≤ T := by exact_mod_cast ht
  have p : 0 < (T:ℝ) := by linarith
  let X := ⌊(T:ℝ)^(1/10000:ℝ)⌋₊
  let Y := (T:ℝ)^(51/100:ℝ)
  let L := 1+Real.log T
  have l : 1 ≤ L := by dsimp [L]; linarith
  have s := (show (1/10000:ℝ) ≤ 51/100 by norm_num)
  have uy := (show (51/100:ℝ) ≤ 1 by norm_num)
  have hX : 1 ≤ X := (Nat.one_le_floor_iff _).mpr (by linarith)
  have xp : (X:ℝ) ≤ (T:ℝ)^(1/10000:ℝ) := Nat.floor_le (by positivity)
  have hy : (T:ℝ)^(1/10000:ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le t s
  have y : 16 ≤ Y := hxc.trans hy
  have yt : Y ≤ (T:ℝ) := (Real.rpow_le_rpow_of_exponent_le t uy).trans_eq (Real.rpow_one _)
  have y' : Y ≤ (T:ℝ)^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le t (by linarith [(show (51/100:ℝ) ≤ 1 by norm_num)])
  have gap : 1/Real.log T ≤ σ-1/2 := (div_le_iff₀ (by linarith)).mpr
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr hσ.1) (sub_nonneg.mpr hlog),hlog,hσ.1])
  have hu := hunit ht (by linarith [hσ.1] : 1/2 ≤ σ) S hS
  apply hII S scales ht hσ xp (fun z i => ⟨(hS z i).2.1,(hS z i).2.2.2⟩) hu
  intro z i
  obtain ⟨a,b,c,f,g⟩ := hS z i
  apply (hd X Y z hX (Nat.cast_le.mp (xp.trans (hy.trans yt))) (xp.trans hy) y y'
    (gap.trans (by linarith)) c f g a).resolve_left
  intro det
  let U := ⌊Y⌋₊
  let I := Ingham.blocks X U
  let D := inghamRieszCoeff X Y
  have un : 1 ≤ U := (Nat.one_le_floor_iff _).mpr (by linarith)
  have j : (I.card:ℝ) ≤ 4*L := by
    apply (Ingham.block_count un).trans
    dsimp [L]
    linarith only [Real.log_nonneg t,Real.log_le_log (by exact_mod_cast (zero_lt_one.trans_le un) : 0 < (U:ℝ))
      ((Nat.floor_le (by linarith : 0 ≤ Y)).trans yt)]
  have sm (k : ℕ) (ik : k ∈ I) :
      ‖dirichletPoly (Ingham.blockCoeff D X U k) (2*2^k) z‖ ≤ 1/(64*L) :=
    le_of_not_ge (fun r => quiet z i ⟨k,ik,r⟩)
  rw [Ingham.tail_by_blocks] at det
  have r := (det.trans (norm_sum_le ..)).trans (sum_le_sum sm)
  rw [sum_const,nsmul_eq_mul] at r
  have v := r.trans (mul_le_mul_of_nonneg_right j (by positivity))
  rw [show 4*L*(1/(64*L)) = (1/16:ℝ) by field_simp;ring] at v
  norm_num at v

#print axioms slab_band
end LocalLegendre.RunQuarter
