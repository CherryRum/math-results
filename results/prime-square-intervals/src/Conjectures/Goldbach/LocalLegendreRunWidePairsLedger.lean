import Conjectures.Goldbach.LocalLegendreRunTandemRoom

/-! Separate the height times width contribution from the fourth power of the length. -/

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

theorem ledger (s : Size N P) (d : D ≤ 4) (u : W ≤ N^(691/1000:ℝ)) :
    budget P D (2*W) (2*N^(1001/1000:ℝ)) (slack N) ≤
      (slack N)^3*((P:ℝ)^2*N^(1692/1000:ℝ)+(P:ℝ)^4) := by
  have x := s.big
  have xp : 1 ≤ slack N := by linarith only [x]
  have np := zero_lt_one.trans_le s.base
  have lp := log_nonneg (one_length s)
  have pp := zero_lt_one.trans_le (one_length s)
  have l := log_le_log pp (small_length s)
  have q : 1+log P ≤ slack N := by linarith only [s.log,l,lp]
  have r : 1+log ((P:ℝ)*P) ≤ slack N := by
    rw [Real.log_mul pp.ne' pp.ne']
    linarith only [s.log,l]
  have w' := u.trans ((Real.rpow_le_rpow_of_exponent_le s.base
    (by norm_num : (691/1000:ℝ) ≤ 77/100)).trans s.lo)
  have e : 2*W+4*P*(1+log P) ≤ 6*(P:ℝ)*slack N := by
    linarith only [w',mul_le_mul_of_nonneg_left q pp.le,le_mul_of_one_le_right pp.le xp]
  have d' : (D:ℝ)+1 ≤ 5 := by exact_mod_cast (show D+1≤5 by omega)
  have f : 4*(P:ℝ)^2*(D+1:ℝ)*(1+log ((P:ℝ)*P)) ≤ 4*(P:ℝ)^2*5*slack N := by
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_length s) (one_length s))
    gcongr
  unfold budget
  rw [mul_add ((slack N)^3)]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ (P:ℝ)^2*slack N))
      (by positivity : 0 ≤ 2*N^(1001/1000:ℝ))).trans
    rw [show (1692/1000:ℝ)=691/1000+1001/1000 by norm_num,Real.rpow_add np]
    have z : 4*slack N ≤ (slack N)^3 := by
      nlinarith only [x,mul_nonneg (show 0≤ slack N by linarith) (sub_nonneg.mpr
        (show 4≤(slack N)^2 by nlinarith only [x]))]
    convert mul_le_mul_of_nonneg_right z (by positivity : 0 ≤
      (P:ℝ)^2*(N^(691/1000:ℝ)*N^(1001/1000:ℝ))) using 1
    ring
  have := log_nonneg (one_le_mul_of_one_le_of_one_le (one_length s) (one_length s))
  apply (mul_le_mul (mul_le_mul_of_nonneg_left e pp.le) f (by positivity) (by positivity)).trans
  have z := mul_le_mul_of_nonneg_right (by linarith only [x] : (120:ℝ) ≤ slack N)
    (by positivity : 0 ≤ (slack N)^2*(P:ℝ)^4)
  convert z using 1 <;> ring

#print axioms ledger
end LocalLegendre.RunWidePairs
