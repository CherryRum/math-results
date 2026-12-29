import Conjectures.Goldbach.LocalLegendreRunTandemRoom

/-! Exponent check for the two contributions. The critical input is a mean on pairs, not a worst row bound. -/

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
open LocalLegendre.RunTandem (Size slack one_length)

theorem terms (s : Size N P) (lo : N^(79/100:ℝ) ≤ P) (r : σ ∈ Set.Icc (1/2:ℝ) (84/100)) :
    (slack N)^44*(P:ℝ)^(-4*σ)*((P:ℝ)^2*N^(1692/1000:ℝ)) ≤ N^(397/100*(1-σ)) ∧
    (slack N)^44*(P:ℝ)^(-4*σ)*(P:ℝ)^4 ≤ N^(397/100*(1-σ)) := by
  have np := zero_lt_one.trans_le s.base
  have pp := zero_lt_one.trans_le (one_length s)
  have b : (slack N)^44 = N^(44/10000:ℝ) := by
    unfold slack
    rw [←Real.rpow_mul_natCast np.le]
    norm_num
  rw [b]
  constructor
  · rw [←mul_assoc,mul_assoc (N^(44/10000:ℝ)),←Real.rpow_add_natCast pp.ne']
    push_cast
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) lo
        (by linarith [r.1] : -4*σ+2 ≤ 0))
      (by positivity : 0 ≤ N^(44/10000:ℝ)))
      (by positivity : 0 ≤ N^(1692/1000:ℝ))).trans
    rw [←Real.rpow_mul np.le,←Real.rpow_add np,←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le s.base (by linarith only [r.2])
  rw [mul_assoc,←Real.rpow_add_natCast pp.ne']
  push_cast
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pp.le s.hi
    (by linarith [r.2] : 0 ≤ -4*σ+4)) (by positivity : 0 ≤ N^(44/10000:ℝ))).trans
  rw [←Real.rpow_mul np.le,←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le s.base (by linarith only [r.2])

theorem pay_both (s : Size N P) (lo : N^(79/100:ℝ) ≤ P) (r : σ ∈ Set.Icc (1/2:ℝ) (84/100)) :
    (slack N)^43*(P:ℝ)^(-4*σ)*((P:ℝ)^2*N^(1692/1000:ℝ)+(P:ℝ)^4) ≤
      N^(397/100*(1-σ)) := by
  have x := s.big
  have y : 0 < slack N := by linarith
  obtain ⟨a,b⟩ := terms s lo r
  have z := add_le_add a b
  rw [←mul_add,←two_mul] at z
  apply le_of_mul_le_mul_left _ y
  have t : 0 ≤ N^(397/100*(1-σ)) := Real.rpow_nonneg (zero_le_one.trans s.base) _
  apply le_trans _ (mul_le_mul_of_nonneg_right (by linarith only [x] : (2:ℝ) ≤ slack N) t)
  convert z using 1
  ring

#print axioms terms
#print axioms pay_both
end LocalLegendre.RunWidePairs
