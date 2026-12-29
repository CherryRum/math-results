import Conjectures.Goldbach.LocalLegendreRunCurveBoxToll
import Conjectures.Goldbach.LocalLegendreRunShiftGridCritical

/-! The dyadic interval and the integer horizontal strip have compatible widths. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods

namespace LocalLegendre.RunCurveBox
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

open RunShiftGrid (Regime edge variation depth test span peak corr)
open RunTandem (Room slack)
open RunQuarter (smallX)
variable {N a d u v : ℝ} {T i l r h : ℕ}

def width (N a : ℝ) := ⌊N^(a-122/1000)⌋₊
def ratio (N : ℝ) := N^(122/1000:ℝ)

theorem slack_pow (n : Room N) (k : ℕ) : slack N^k = N^(k*(1/10000:ℝ)) := by
  unfold slack
  rw [mul_comm, Real.rpow_mul (zero_le_one.trans n.base),Real.rpow_natCast]

theorem smooth_edge (n : Room N) (g : Regime N T i a) : Smooth (edge i) (slack N) := by
  have y : (edge i:ℝ) ≤ N := by
    rw [g.power]
    exact Real.rpow_le_self_of_one_le n.base (by linarith [g.hi])
  refine ⟨by linarith [n.big],fun k p q => n.div k p ?_,?_⟩
  · exact ((Nat.cast_le.mpr q).trans y).trans (le_self_pow₀ n.base (by decide))
  intro k p q
  have z := Real.log_le_log (show 0 < (k:ℝ) by exact_mod_cast (show 0 < k from p))
    ((Nat.cast_le.mpr q).trans y)
  linarith only [Real.log_nonneg n.base,z,n.log]

theorem floor_edge (n : Room N) (g : Regime N T i a) (m : 2^i ≤ l*smallX T) :
    (edge i:ℝ) ≤ slack N^3*l := by
  have t : (smallX T:ℝ) ≤ slack N^2 := by
    rw [slack_pow n]
    convert (RunShiftGrid.short_x g).2.1 using 2
    norm_num
  calc
    _ ≤ 2*((l:ℝ)*smallX T) := by unfold edge;exact_mod_cast Nat.mul_le_mul_left 2 m
    _ ≤ slack N*(l*slack N^2) :=
      mul_le_mul (by linarith [n.big]) (mul_le_mul_of_nonneg_left t (by positivity))
        (by positivity) (by linarith [n.big])
    _ = _ := by ring

theorem width_bounds (n : Room N) (g : Regime N T i a) :
    depth N a ≤ width N a ∧ (width N a:ℝ)*ratio N ≤ edge i ∧
      (edge i:ℝ) ≤ 2*width N a*ratio N := by
  have p := zero_lt_one.trans_le n.base
  have m : 2 ≤ N^(a-122/1000) := g.scales.slack.trans
    (Real.rpow_le_rpow_of_exponent_le n.base (by linarith [g.lo]))
  have b : 1 ≤ width N a := (Nat.one_le_floor_iff _).mpr (by linarith)
  have q : N^(a-122/1000) ≤ 2*width N a := by
    have t : 1 ≤ (width N a:ℝ) := by exact_mod_cast b
    unfold width at *
    linarith only [t,Nat.lt_floor_add_one (N^(a-122/1000))]
  have j : N^(a-122/1000)*ratio N = (edge i:ℝ) := by
    rw [g.power,ratio,←Real.rpow_add p,sub_add_cancel]
  have u : 0 ≤ ratio N := by unfold ratio;positivity
  exact ⟨Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le n.base (by linarith [g.hi])),
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) u).trans_eq j,
    j.symm.trans_le (mul_le_mul_of_nonneg_right q u)⟩

theorem fit (n : Room N) (g : Regime N T i a) (m : 2^i ≤ l*smallX T) :
    width N a ≤ l := by
  have t : slack N^3 ≤ ratio N := by
    rw [slack_pow n]
    exact Real.rpow_le_rpow_of_exponent_le n.base (by norm_num)
  have z := (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (width N a))).trans
    ((width_bounds n g).2.1.trans (floor_edge n g m))
  rw [mul_comm (width N a:ℝ)] at z
  have p := n.big
  exact Nat.cast_le (α := ℝ) |>.mp (le_of_mul_le_mul_left z (by positivity))

#print axioms slack_pow
#print axioms smooth_edge
#print axioms floor_edge
#print axioms width_bounds
#print axioms fit
end LocalLegendre.RunCurveBox
