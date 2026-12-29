import Conjectures.Goldbach.LocalLegendreRunShiftGridFull
import Conjectures.Goldbach.LocalLegendreRunShiftGridGeometry

/-! Evaluate the length and all logarithmic factors in the sampling estimate. -/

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


def length (N a : ℝ) (i : ℕ) := edge i * edge i + depth N a
def slots (N : ℝ) := ⌊span N⌋₊ + 1

theorem sizes (r : Regime N T i a) :
    (slots N:ℝ) ≤ length N a i ∧ (length N a i:ℝ) ≤ 2*N^(2*a) ∧
    (length N a i:ℝ) ≤ N^2 := by
  have n := r.scales.base
  have np := zero_lt_one.trans_le n
  have v : (length N a i:ℝ) = N^(2*a)+(depth N a:ℝ) := by
    rw [length,Nat.cast_add,Nat.cast_mul,r.power,←Real.rpow_add np,two_mul]
  have p : 2*N^(761/1000:ℝ) ≤ N^(2*a) := by
    apply (mul_le_mul_of_nonneg_right r.scales.slack (by positivity : 0 ≤ N^(761/1000:ℝ))).trans
    rw [←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith [r.lo])
  have t : (length N a i:ℝ) ≤ 2*N^(2*a) := by
    have g := (depth_est r).2.1.trans (Real.rpow_le_rpow_of_exponent_le n
      (show 2*a-925/1000 ≤ 2*a by linarith))
    linarith
  refine ⟨(time_grid n).trans (p.trans (by rw [v];exact le_add_of_nonneg_right (by positivity))),t,?_⟩
  apply t.trans
  apply (mul_le_mul_of_nonneg_right r.scales.slack (by positivity : 0 ≤ N^(2*a))).trans
  rw [← Real.rpow_add np,← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le n (by linarith [r.hi])

def unitTax : ℝ := 9*(2+2*π)*2*5^4

theorem tax_bound (r : Regime N T i a) :
    tax (slots N) (length N a i) ≤ unitTax * (1+log T)^4 * N^(2*a) := by
  obtain ⟨e,f,t⟩ := sizes r
  have n := r.scales.base
  have k := zero_lt_one.trans_le n
  have p : 0 < (length N a i:ℝ) := lt_of_lt_of_le (by unfold slots; positivity) e
  have w : 1 ≤ (length N a i:ℝ) := le_trans (by unfold slots;push_cast;linarith [Nat.cast_nonneg (α := ℝ) ⌊span N⌋₊]) e
  have z := log_nonneg w
  have g := log_control r p t
  have b : 2*(slots N:ℝ)+2*π*length N a i ≤ (2+2*π)*(2*N^(2*a)) := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (e.trans f) (by norm_num))
      (mul_le_mul_of_nonneg_left f (by positivity))
  unfold tax unitTax
  apply (mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 9))
    (pow_le_pow_left₀ (by positivity) g 4) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

#print axioms sizes
#print axioms tax_bound
end LocalLegendre.RunShiftGrid
