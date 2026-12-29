import Conjectures.Goldbach.LocalLegendreRunWidePairsBalance
import Conjectures.Goldbach.LocalLegendreRunWidePairsLedger

/-! Pay the two samplings, four coefficient factors and the detection threshold uniformly in the strip. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunWidePairs
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}
open LocalLegendre.RunTandem (Size slack budget one_length small_length)

theorem saving (s : Size N P) (lo : N^(79/100:ℝ) ≤ P) (r : σ ∈ Set.Icc (1/2:ℝ) (84/100))
    (k : 0 ≤ K) (j : K ≤ slack N) (u : W ≤ N^(691/1000:ℝ)) :
    (9*K)^2*((slack N^5*(P:ℝ)^(-σ)*(1+log P)^2)^4 *
      budget P 4 (2*W) (2*N^(1001/1000:ℝ)) (slack N)) * (slack N^2)^4 ≤
        N^(397/100*(1-σ)) := by
  have x := s.big
  have xp : 0 < slack N := by linarith only [x]
  have np := zero_lt_one.trans_le s.base
  have pp := zero_lt_one.trans_le (one_length s)
  have lp := Real.log_nonneg (one_length s)
  have l := Real.log_le_log pp (small_length s)
  have q : 1+log P ≤ slack N := by linarith only [s.log,l,lp]
  have d := ledger s (by decide : 4 ≤ 4) u
  have a : 9*K ≤ slack N*slack N := mul_le_mul (by linarith only [x]) j k xp.le
  have b : slack N^5*(P:ℝ)^(-σ)*(1+log P)^2 ≤
      slack N^5*(P:ℝ)^(-σ)*slack N^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q 2) (by positivity)
  apply le_trans _ (pay_both s lo r)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (slack N^5*(P:ℝ)^(-σ)*(1+log P)^2)^4))
    (sq_nonneg (9*K))) (by positivity : 0 ≤ (slack N^2)^4)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) a 2)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 4) (by positivity :
      0 ≤ slack N^3*((P:ℝ)^2*N^(1692/1000:ℝ)+(P:ℝ)^4))) (by positivity) (by positivity))
    (by positivity : 0 ≤ (slack N^2)^4)).trans_eq
  rw [show (P:ℝ)^(-4*σ)=((P:ℝ)^(-σ))^4 by
    rw [←Real.rpow_mul_natCast pp.le];congr 1;push_cast;ring]
  ring

#print axioms saving
end LocalLegendre.RunWidePairs
