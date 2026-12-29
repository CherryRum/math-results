import Conjectures.Goldbach.LocalLegendreRunShiftGridBalance

/-! Reserve an extra reciprocal weight to absorb a possible main term from slowly varying phases. -/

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


def reserve (N a : ℝ) (h : ℕ) :=
  (depth N a:ℝ)*N^(2*a-44/1000) * ((h:ℝ)+1)⁻¹

theorem total_reserve (n : RunTandem.Room N) (g : Regime N T i a) :
    ∑ h ∈ range (depth N a), reserve N a h ≤ depth N a * target N a / 4 := by
  have p := zero_lt_one.trans_le n.base
  have x : 0 < (depth N a:ℝ) := by exact_mod_cast (depth_est g).1
  have k : (depth N a:ℝ) ≤ N^2 := by
    apply (depth_est g).2.1.trans
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le n.base (by linarith [g.hi])
  have j : (harmonic (depth N a):ℝ) ≤ RunTandem.slack N := by
    apply (harmonic_le_one_add_log _).trans
    apply le_trans _ n.log
    have b := log_le_log x k
    rw [log_pow] at b
    push_cast at b
    linarith
  have r : ∑ h ∈ range (depth N a), ((h:ℝ)+1)⁻¹ ≤ N^(1/10000:ℝ) := by
    unfold harmonic RunTandem.slack at j
    simpa [Rat.cast_sum] using j
  unfold reserve target
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (depth N a:ℝ)*N^(2*a-44/1000))).trans
  rw [mul_assoc,←Real.rpow_add p,le_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ x.le
  have f : 4 ≤ N^(1/10000:ℝ) := (by norm_num : (4:ℝ) ≤ 200).trans n.big
  apply (mul_le_mul_of_nonneg_left f (by positivity)).trans
  rw [←Real.rpow_add p]
  exact Real.rpow_le_rpow_of_exponent_le n.base (by linarith)

#print axioms total_reserve
end LocalLegendre.RunShiftGrid
