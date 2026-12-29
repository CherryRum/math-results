import Conjectures.Goldbach.LocalLegendreRunShiftGridHeight

/-! A sufficient three-term estimate. The hypotheses here bound only parameters, not exponential sums. -/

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


def variation (N a u : ℝ) := 1 + u * depth N a / N^(2*a)
def test (N a u : ℝ) (h : ℕ) :=
  N^(2*a) * (N^(2/1000:ℝ) * N^(2*a) / (u*h) +
    N^(2/1000:ℝ)*variation N a u * (N^(-122/1000:ℝ) + N^(122/1000-a/2)))

theorem upper (g : Regime N T i a) (v : u ≤ N^(10002/10000:ℝ)) :
    variation N a u ≤ 2*N^(752/10000:ℝ) := by
  have n := g.scales.base
  have p := zero_lt_one.trans_le n
  have h : u * depth N a / N^(2*a) ≤ N^(752/10000:ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < N^(2*a))]
    apply (mul_le_mul v (depth_est g).2.1 (by positivity) (by positivity)).trans
    rw [←Real.rpow_add p,←Real.rpow_add p]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith)
  unfold variation
  linarith [Real.one_le_rpow n (by norm_num : (0:ℝ) ≤ 752/10000)]

theorem high_frequency (n : RunTandem.Room N) (g : Regime N T i a)
    (v : u ≤ N^(10002/10000:ℝ)) :
    N^(2*a)*(N^(2/1000:ℝ)*variation N a u * (N^(-122/1000:ℝ) + N^(122/1000-a/2))) ≤ target N a /4 := by
  have p := zero_lt_one.trans_le n.base
  have t : N^(122/1000-a/2) ≤ N^(-122/1000:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le n.base (by linarith [g.lo])
  have y := add_le_add (le_refl (N^(-122/1000:ℝ))) t
  rw [← two_mul] at y
  have e := mul_le_mul (mul_le_mul_of_nonneg_left (upper g v)
    (by positivity : 0 ≤ N^(2/1000:ℝ))) y (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ N^(2*a))).trans
  unfold target
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  calc
    _ = 16*N^(2*a+2/1000+752/10000+ -122/1000) := by
      rw [Real.rpow_add p,Real.rpow_add p,Real.rpow_add p]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((by norm_num : (16:ℝ) ≤ 200).trans (show 200 ≤ N^(1/10000:ℝ) from n.big)) (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_add p]
      exact Real.rpow_le_rpow_of_exponent_le n.base (by linarith)

#print axioms upper
#print axioms high_frequency
end LocalLegendre.RunShiftGrid
