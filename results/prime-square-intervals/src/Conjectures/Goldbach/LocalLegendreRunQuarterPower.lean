import Conjectures.Goldbach.LocalLegendreRunNarrowEnergy
import Conjectures.Goldbach.LocalLegendreRunNarrowMean
import Conjectures.Goldbach.LocalLegendreRunQuarterScale

/-! Switch from the powered large-value bound to the translated second moment at real part three quarters. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunQuarter
set_option maxHeartbeats 2500000

open RunTwoScale (cost cost_nonneg rateAt)
open RunNarrow (slab_energy mean_bound meanConst)

theorem power_bound (K : ℕ) {H : ℝ} (hH : 0 < H) :
    ∃ m : ℕ, ∃ D > (0:ℝ), ∀ {T M k : ℕ} {σ W u : ℝ}, 1 ≤ T → 1 ≤ M → k ≤ K →
      σ ∈ Set.Icc (1/2:ℝ) 1 → 1 ≤ W → W ≤ T →
      1+Real.log (((2*M)^k:ℕ):ℝ) ≤ 5*(1+Real.log T) →
      ∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ n.divisors.card) → (∀ n, n < M → a n = 0) →
      ∀ S : Finset ℂ, (∀ z∈S, z.re ∈ Set.Icc σ (σ+1) ∧ u ≤ z.im ∧ z.im ≤ u + W) →
      (∀ u : ℝ, ((S.filter (fun z => u ≤ z.im ∧ z.im ≤ u+1)).card:ℝ) ≤ H*(1+Real.log T)) →
      (∀ z∈S, 1/(64*(1+Real.log T)) ≤ ‖dirichletPoly a (2*M) z‖) →
      (S.card:ℝ) ≤ D*(1+Real.log T)^m*cost W (((2*M)^k:ℕ):ℝ) σ := by
  let d : ℕ := 2^(4*K)
  let C : ℝ := 4^K*5^d*((1+8000*π)*5)
  have hc : 0 < C := by dsimp [C]; positivity
  let D := 1280*H*(C+C^3)*64^(K*6)
  have u₀ : 0 < D := by unfold D;positivity
  refine ⟨max (2+(d+1)*3+K*6) (5+d+K*2),max D (meanConst H K d),lt_of_lt_of_le u₀ (le_max_left ..),?_⟩
  intro T M k σ W u hT hM hk hs w wl logP a ha lo S hS hcell hdet
  have t : (1:ℝ) ≤ T := by exact_mod_cast hT
  have t' : 0 < (T:ℝ) := by linarith
  let P := (2*M)^k
  have hp : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have p : (1:ℝ) ≤ P := by exact_mod_cast hp
  let Z := cost W (P:ℝ) σ
  have z₁ : (P:ℝ)^(2*(1-σ)) ≤ Z := le_max_left ..
  have z₂ : W*(P:ℝ)^(rateAt σ) ≤ Z := le_max_right ..
  have y : 0 ≤ Z := cost_nonneg (Nat.cast_nonneg _) _
  let L := 1+Real.log T
  have l : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg t]
  have logT : 1+Real.log (W+1) ≤ 2*L := by
    have hh := Real.log_le_log (by linarith) (by linarith : W+1 ≤ 2*T)
    rw [Real.log_mul (by norm_num) t'.ne'] at hh
    dsimp [L]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Real.log_nonneg t]
  obtain ⟨b,eqb,bd,supp⟩ := polynomial_power a ha lo k
  let G := 4^K*5^d*L^d*(P:ℝ)^(1-2*σ)
  let B := G*((1+8000*π)*(1+Real.log P))
  have hg : ∑ n ∈ Icc 1 P, ‖b n‖^2*(n:ℝ)^(-2*σ) ≤ G :=
    slab_energy hM hk ⟨(show (0:ℝ) ≤ 1/2 by norm_num).trans hs.1,hs.2⟩ l logP bd supp
  have hb : B ≤ C*L^(d+1)*(P:ℝ)^(1-2*σ) := by
    calc
      _ ≤ G*((1+8000*π)*(5*L)) := by dsimp only [B,G]; gcongr
      _ = _ := by dsimp only [G,C]; rw [pow_succ]; ring
  have hb' : 0 ≤ B := by
    have := Real.log_nonneg p
    dsimp [B,G]; positivity
  have hv (z : ℂ) (hz : z∈S) : 1/(64*L)^K ≤ ‖dirichletPoly b P z‖ := by
    rw [show P = (2*M)^k from rfl,eqb,norm_pow]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (hdet z hz) k)
    change _ ≤ (1/(64*L))^k
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) hk)
  by_cases j : σ ≤ 3/4
  · rw [rateAt,ite_eq_left j] at z₂
    have g := mean_bound b hp w hH l logP (fun z hz => (hS z hz).1)
      (fun z hz => (hS z hz).2) hcell hg hv z₁ z₂
    exact g.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right ..)
      (pow_le_pow_right₀ l (le_max_right ..)) (by positivity) (u₀.trans_le (le_max_left ..)).le) y)
  rw [rateAt,ite_eq_right j] at z₂
  have z : (P:ℝ)^(2*(1-σ))+W*(P:ℝ)^(4-6*σ) ≤ 5*Z :=
    by linarith only [z₁,z₂,y]
  have hv' := huxley_dirichletPoly_large_values S b hp id (by positivity : 0 ≤ 1/(64*L)^K)
    (by positivity : 0 ≤ H*L) w (fun z hz => (hS z hz).1.1)
    (t₀:=u) (fun z hz => ⟨(hS z hz).2.1,by change z.im ≤ _; linarith [(hS z hz).2.2]⟩)
    hcell hg hv
  have g := value_bound w (by linarith : 0 < (P:ℝ)) l logT hc hH hb' hb z hv'
  exact g.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left ..)
    (pow_le_pow_right₀ l (le_max_left ..)) (by positivity) (u₀.trans_le (le_max_left ..)).le) y)

#print axioms power_bound
end LocalLegendre.RunQuarter
