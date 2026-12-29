import Conjectures.Goldbach.LocalLegendreRunNarrowSampling

/-! Evaluate the translated second moment on the left part of the strip. Both the interval length and polynomial length are retained. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunNarrow
set_option maxHeartbeats 2500000

def meanConst (H : ℝ) (K d : ℕ) := 9*H*(4+2*π)*5^4*(4:ℝ)^K*5^d*64^(K*2)

theorem mean_bound {W u L σ H Z : ℝ} {P K d : ℕ} {S : Finset ℂ}
    (a : ℕ → ℂ) (hP : 1 ≤ P) (hw : 1 ≤ W) (hH : 0 < H) (l : 1 ≤ L)
    (lg : 1+log P ≤ 5*L)
    (hr : ∀ z ∈ S,z.re ∈ Set.Icc σ (σ+1))
    (ht : ∀ z ∈ S,u ≤ z.im ∧ z.im ≤ u+W)
    (hc : ∀ v : ℝ,((S.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ H*L)
    (hg : dirichletPolyEnergy a P σ ≤ 4^K*5^d*L^d*(P:ℝ)^(1-2*σ))
    (hv : ∀ z ∈ S,1/(64*L)^K ≤ ‖dirichletPoly a P z‖)
    (z₁ : (P:ℝ)^(2*(1-σ)) ≤ Z) (z₂ : W*(P:ℝ)^(1-2*σ) ≤ Z) :
    (S.card:ℝ) ≤ meanConst H K d*L^(5+d+K*2)*Z := by
  have p : 1 ≤ (P:ℝ) := by exact_mod_cast hP
  have r : 0 < (P:ℝ) := by linarith
  have y : 0 < L := by linarith
  have g : (4*W+2*π*(P:ℝ))*(P:ℝ)^(1-2*σ) ≤ (4+2*π)*Z := by
    have e : (P:ℝ)*(P:ℝ)^(1-2*σ) ≤ Z := by
      calc
        _ = (P:ℝ)^(2*(1-σ)) := by
          rw [show 2*(1-σ)=1+(1-2*σ) by ring,Real.rpow_add r,Real.rpow_one]
        _ ≤ Z := z₁
    linarith only [z₂,mul_le_mul_of_nonneg_left e pi_pos.le]
  have b := sample a hP hw (by positivity : 0 ≤ H*L) hr ht hc
  have c := (sum_le_sum (s:=S) (fun z j => pow_le_pow_left₀
    (by positivity : (0:ℝ) ≤ 1/(64*L)^K) (hv z j) 2)).trans b
  rw [sum_const,nsmul_eq_mul,div_pow,one_pow,←pow_mul,←mul_div_assoc,mul_one] at c
  have f : 0 ≤ 1+log P := by linarith [Real.log_nonneg p]
  rw [←div_le_div_iff_of_pos_right (by positivity : 0 < (64*L)^(K*2))]
  apply c.trans
  calc
    _ ≤ 9*(H*L)*((4*W+2*π*P)*(5*L)^4*(4^K*5^d*L^d*(P:ℝ)^(1-2*σ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f lg 4) (by positivity)) hg
        (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 9*(H*L)*(5*L)^4*(4^K*5^d*L^d)*((4*W+2*π*P)*(P:ℝ)^(1-2*σ)) := by ring
    _ ≤ 9*(H*L)*(5*L)^4*(4^K*5^d*L^d)*((4+2*π)*Z) :=
      mul_le_mul_of_nonneg_left g (by positivity)
    _ = _ := by
      unfold meanConst
      rw [pow_add L (5+d) (K*2),pow_add L 5 d,mul_pow (64:ℝ)]
      field_simp

#print axioms mean_bound
end LocalLegendre.RunNarrow
