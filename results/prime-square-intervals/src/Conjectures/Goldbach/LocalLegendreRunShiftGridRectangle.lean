import Conjectures.Goldbach.LocalLegendreRunShiftGridWeil

/-! Discrepancy in rectangles on the modular hyperbola. The second edge can be arbitrarily long. -/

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

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]

def toll (q : ℕ) (h : ℤ) := rate q h * (2*(q.divisors.card * (1+log q)))

theorem rectangle (h A B : ℤ) {L : ℕ} (s : L ≤ q) (R : ℕ) :
    ‖boxCount q h A B L R - (R:ℂ)*unitCount q A L / q‖ ≤ toll q h := by
  have p : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have n : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have t : 0 ≤ rate q h := rate_nonneg h
  apply le_of_mul_le_mul_left _ p
  conv_lhs => rw [←Complex.norm_natCast (n := q),←norm_mul,mul_sub,mul_div_cancel₀ _ n,fluctuation]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum fun k u => mode_le h A B s R u).trans
  rw [←mul_sum,sum_add_distrib,sum_Ico_reflect (harmonicPiece q) 1 (m:=q) (n:=q) (by omega)]
  simp only [Nat.add_sub_cancel_left,Nat.add_sub_cancel_right,←two_mul]
  unfold toll
  rw [←mul_assoc (q:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (harmonic_estimate q) (by norm_num)) (by positivity)

#print axioms rectangle
end LocalLegendre.RunShiftGrid
