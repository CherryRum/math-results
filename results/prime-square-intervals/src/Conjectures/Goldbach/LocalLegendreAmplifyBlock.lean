import Conjectures.Goldbach.LocalLegendreAmplifyEnergy
import Conjectures.Goldbach.LocalLegendreAmplifyValues
import Conjectures.Goldbach.LocalLegendreAmplifyChoose

/-! A common large-value estimate even when the amplifying power varies by block. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.Amplify
set_option maxHeartbeats 1300000

theorem block_count {e H : ℝ} (he : valid e) (hH : 0 < H) :
    ∃ m : ℕ, ∃ D > (0:ℝ), ∀ {T M : ℕ} {σ : ℝ}, 1 ≤ T → 1 ≤ M →
      σ ∈ Set.Icc (79/100:ℝ) 1 → (T:ℝ)^(short e) ≤ 2*M →
      (M:ℝ) ≤ (T:ℝ)^(lengthExp e (1-σ)) →
      ∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ n.divisors.card) → (∀ n, n < M → a n = 0) →
      ∀ S : Finset ℂ, (∀ z∈S, σ ≤ z.re ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
      (∀ u : ℝ, ((S.filter (fun z => u ≤ z.im ∧ z.im ≤ u+1)).card:ℝ) ≤ H*(1+Real.log T)) →
      (∀ z∈S, 1/(64*(1+Real.log T)) ≤ ‖dirichletPoly a (2*M) z‖) →
      (S.card:ℝ) ≤ D*(1+Real.log T)^m*(T:ℝ)^(rate e (1-σ)) := by
  obtain ⟨K,power⟩ := choose_power he
  let d : ℕ := 2^(4*K)
  let C : ℝ := 4^K*5^d*((1+8000*π)*5)
  have hc : 0 < C := by dsimp [C]; positivity
  refine ⟨2+(d+1)*3+K*6,1280*H*(C+C^3)*64^(K*6),by positivity,?_⟩
  intro T M σ hT hM hs hlo hhi a ha lo S hS hcell hdet
  have t : (1:ℝ) ≤ T := by exact_mod_cast hT
  have t' : 0 < (T:ℝ) := by linarith
  obtain ⟨k,hk,pl,ph⟩ := power t (by linarith [hs.1] : 1-σ ≤ 21/100) hlo
    (mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 2))
  let P := (2*M)^k
  have hp : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have p : (1:ℝ) ≤ P := by exact_mod_cast hp
  have eq : (P:ℝ) = (2*(M:ℝ))^k := by dsimp [P]; push_cast; rfl
  rw [← eq] at pl ph
  obtain ⟨logP,z⟩ := endpoint_bounds he t p hs pl ph
  let L := 1+Real.log T
  have l : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg t]
  have logT : 1+Real.log ((T:ℝ)+1) ≤ 2*L := by
    have hh := Real.log_le_log (by linarith) (by linarith : (T:ℝ)+1 ≤ 2*T)
    rw [Real.log_mul (by norm_num) t'.ne'] at hh
    dsimp [L]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Real.log_nonneg t]
  obtain ⟨b,eqb,bd,supp⟩ := polynomial_power a ha lo k
  let G := 4^K*5^d*L^d*(P:ℝ)^(1-2*σ)
  let B := G*((1+8000*π)*(1+Real.log P))
  have hg : ∑ n ∈ Icc 1 P, ‖b n‖^2*(n:ℝ)^(-2*σ) ≤ G :=
    energy hM hk hs l logP bd supp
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
  have hv' := huxley_dirichletPoly_large_values S b hp id (by positivity : 0 ≤ 1/(64*L)^K)
    (by positivity : 0 ≤ H*L) t (fun z hz => (hS z hz).1)
    (t₀:=(T:ℝ)) (fun z hz => ⟨(hS z hz).2.1,by change z.im ≤ _; linarith [(hS z hz).2.2]⟩)
    hcell hg hv
  exact value_bound t (by linarith : 0 < (P:ℝ)) l logT hc hH hb' hb z hv'

#print axioms block_count
end LocalLegendre.Amplify
