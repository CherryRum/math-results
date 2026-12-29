import Conjectures.Goldbach.LocalLegendreRunShiftGridScale
import Conjectures.Goldbach.LocalLegendreRunShiftGridCounts

/-! Check the near-diagonal and frequency-error terms uniformly throughout the critical strip. -/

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


open RunTandem (Room slack)
def target (N a : ℝ) := N^(2*a-42/1000)
def bound (N a : ℝ) := 2*slack N*N^(2*a)
def quota (N a : ℝ) := (depth N a:ℝ)*N^(-43/1000:ℝ)

theorem quota_pos (r : Regime N T i a) : 1 ≤ quota N a := by
  have n := r.scales.base
  have np := zero_lt_one.trans_le n
  have g := (depth_est r).2.2
  unfold quota
  have t := mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ N^(-43/1000:ℝ))
  rw [←Real.rpow_add np] at t
  have b := r.scales.slack.trans (Real.rpow_le_rpow_of_exponent_le n
    (show (1/10000:ℝ) ≤ 2*a-925/1000 + -43/1000 by linarith [r.lo]))
  linarith

theorem loss (n : Room N) (a : ℝ) :
    (2*drift N)^2 * bound N a ≤ target N a / 4 ∧
    12*quota N a * bound N a ≤ depth N a * target N a := by
  have v := n.base
  have np := zero_lt_one.trans_le v
  have w := n.big
  unfold drift bound target quota
  unfold slack at *
  constructor
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    calc
      _ = 32 * N^(-15/100*2 + 1/10000 + 2*a) := by
        rw [Real.rpow_add np,Real.rpow_add np,Real.rpow_mul np.le (-15/100) 2,Real.rpow_two]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : 32 ≤ N^(1/10000:ℝ)) (by positivity)
      _ ≤ _ := by
        rw [←Real.rpow_add np]
        exact Real.rpow_le_rpow_of_exponent_le v (by linarith)
  calc
    _ = (depth N a:ℝ) * (24 * N^(-43/1000+1/10000+2*a)) := by
      rw [Real.rpow_add np,Real.rpow_add np]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (mul_le_mul_of_nonneg_right (by linarith : 24 ≤ N^(1/10000:ℝ))
        (by positivity : 0 ≤ N^(-43/1000+1/10000+2*a))).trans
      rw [←Real.rpow_add np]
      exact Real.rpow_le_rpow_of_exponent_le v (by linarith)

theorem counts (n : Room N) (g : Regime N T i a) {l r : ℕ} (x : 1 ≤ l)
    (v : r ≤ edge i) (h : ℕ) : ((shell l r h).card:ℝ) ≤ bound N a := by
  have p := zero_lt_one.trans_le n.base
  have b : (r:ℝ) ≤ N^a := (Nat.cast_le.mpr v).trans_eq g.power
  have k : (r:ℝ) ≤ N := b.trans ((Real.rpow_le_rpow_of_exponent_le n.base
    (show a ≤ 1 by linarith [g.hi])).trans_eq (Real.rpow_one _))
  apply (shell_le n x k h).trans
  unfold bound
  rw [mul_comm (2:ℝ) a,Real.rpow_mul p.le,Real.rpow_two]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 2)
    (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ) ≤ 200).trans n.big))

#print axioms quota_pos
#print axioms loss
#print axioms counts
end LocalLegendre.RunShiftGrid
