import Conjectures.Goldbach.LocalLegendreRunNarrowIntegral
import Conjectures.Goldbach.LocalLegendreRunQuarterScale

/-! The full fourth moment is sufficient even though the window is shorter than its height. Keep the fourth power of the small mollifier. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunQuarter
set_option maxHeartbeats 2500000

theorem exponent {T N X σ : ℝ} (sc : Scales N T) (h : 1 ≤ T)
    (s : σ ∈ Set.Icc (59/100:ℝ) 1) (p : 0 ≤ X) (x : X ≤ T^(1/10000:ℝ)) :
    T*X^4 ≤ N^(1994/1000*(1-σ))*((T^(51/100:ℝ))^(σ-1/2))^4 := by
  have t : 0 < T := by linarith
  have n : 0 < N := zero_lt_one.trans_le sc.base
  have u : T^(1993/1000*(1-σ)) ≤ N^(1994/1000*(1-σ)) := by
    apply (Real.rpow_le_rpow t.le sc.hi (by linarith [s.2] : 0 ≤ 1993/1000*(1-σ))).trans
    rw [←Real.rpow_mul n.le]
    exact Real.rpow_le_rpow_of_exponent_le sc.base (by unfold e;linarith [s.2])
  apply le_trans _ (mul_le_mul_of_nonneg_right u (by positivity))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p x 4) t.le).trans
  rw [←Real.rpow_mul_natCast t.le,←Real.rpow_mul t.le,←Real.rpow_mul_natCast t.le,
    ←Real.rpow_add t]
  conv_lhs => lhs; rw [←Real.rpow_one T]
  rw [←Real.rpow_add t]
  apply Real.rpow_le_rpow_of_exponent_le h
  push_cast
  linarith [s.1]

theorem scaled {T N X σ A C K L R : ℝ} (sc : Scales N T) (h : 1 ≤ T)
    (s : σ ∈ Set.Icc (59/100:ℝ) 1) (p : 0 ≤ X) (x : X ≤ T^(1/10000:ℝ))
    (a : 0 < A) (c : 0 < C) (k : 0 < K) (l : 0 < L)
    (u : R*(((T^(51/100:ℝ))^(σ-1/2))/(8*A*L))^4 ≤ C*(K*L)*T*L^4*X^4) :
    R ≤ C*K*(8*A)^4*L^9*N^(1994/1000*(1-σ)) := by
  have t : 0 < T := by linarith
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)] at u
  apply le_of_mul_le_mul_right _ (show 0 < ((T^(51/100:ℝ))^(σ-1/2))^4 by positivity)
  linarith only [u,mul_le_mul_of_nonneg_left (exponent sc h s p x)
    (by positivity : 0 ≤ C*K*(8*A)^4*L^9)]

#print axioms exponent
#print axioms scaled
end LocalLegendre.RunQuarter
