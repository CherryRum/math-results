import Conjectures.Goldbach.LocalLegendreRunShiftGridReduction
import Conjectures.Goldbach.LocalLegendreRunQuarterBand
import Conjectures.Goldbach.LocalLegendreRunQuarterProduct

/-! Parameters for the critical-length tests and the exact saving needed against the full-height estimate. -/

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


def span (N : ℝ) := N^(761/1000:ℝ)
def depth (N a : ℝ) := ⌊N^(2*a-925/1000)⌋₊
def drift (N : ℝ) := N^(-15/100:ℝ)
def level (T : ℕ) := 1/(64*(1+log T))

structure Regime (N : ℝ) (T i : ℕ) (a : ℝ) : Prop where
  scales : Scales N T
  power : (edge i:ℝ) = N^a
  lo : 1983/4000 ≤ a
  hi : a ≤ 511/1000
  block : i ∈ Ingham.blocks (smallX T) ⌊limit T⌋₊

theorem saving (b : 1983/4000 ≤ a) (c : a ≤ 511/1000)
    (h : d ∈ Set.Icc (16/100:ℝ) (41/100)) :
    4*a*d - 41/1000 + RunQuarter.tariff (100001/100000) (2*a) d ≤ 399/100*d := by
  obtain ⟨l,r⟩ := h
  have g := RunTwoScale.rate_mean (1-d)
  unfold RunQuarter.tariff
  rw [add_max]
  apply max_le
  · linarith only [r,mul_le_mul_of_nonneg_right c (by linarith : 0 ≤ d)]
  have e := mul_le_mul_of_nonneg_right g (by linarith : 0 ≤ a)
  rcases le_total d (1/4) with x|x
  · linarith only [l,x,e,mul_le_mul_of_nonpos_right b (by linarith : 8*d-2 ≤ 0)]
  linarith only [r,e,mul_le_mul_of_nonneg_right c (by linarith : 0 ≤ 8*d-2)]

theorem short_x (r : Regime N T i a) :
    1 ≤ smallX T ∧ (smallX T:ℝ) ≤ N^(2/10000:ℝ) ∧ smallX T < 2^i := by
  have n := r.scales.base
  have np := zero_lt_one.trans_le n
  have t := (RunQuarter.width_one n).trans r.scales.lo
  have x : (smallX T:ℝ) ≤ N^(2/10000:ℝ) := by
    apply (Nat.floor_le (by positivity : 0 ≤ (T:ℝ)^(1/10000:ℝ))).trans
    apply (Real.rpow_le_rpow (by positivity) r.scales.hi (by norm_num : (0:ℝ) ≤ 1/10000)).trans
    rw [← Real.rpow_mul np.le]
    exact Real.rpow_le_rpow_of_exponent_le n (by unfold RunQuarter.e;norm_num)
  refine ⟨(Nat.one_le_floor_iff _).mpr (Real.one_le_rpow t (by norm_num)),x,?_⟩
  have g : 2*(smallX T:ℝ) < (edge i:ℝ) := by
    rw [r.power]
    apply lt_of_le_of_lt (mul_le_mul r.scales.slack x (by positivity) (by positivity))
    rw [←Real.rpow_add np]
    exact Real.rpow_lt_rpow_of_exponent_lt (RunQuarter.strict r.scales) (by linarith [r.lo])
  unfold edge at g
  push_cast at g
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  linarith

theorem depth_est (r : Regime N T i a) :
    1 ≤ depth N a ∧ (depth N a:ℝ) ≤ N^(2*a-925/1000) ∧
    N^(2*a-925/1000) ≤ 2*depth N a := by
  have h : 2 ≤ N^(2*a-925/1000) := r.scales.slack.trans
    (Real.rpow_le_rpow_of_exponent_le r.scales.base (by linarith [r.lo]))
  have p : 1 ≤ depth N a := (Nat.one_le_floor_iff _).mpr (by linarith)
  refine ⟨p,Nat.floor_le (by linarith),?_⟩
  have v : (1:ℝ) ≤ depth N a := by exact_mod_cast p
  unfold depth at *
  linarith [Nat.lt_floor_add_one (N^(2*a-925/1000))]

#print axioms saving
#print axioms short_x
#print axioms depth_est
end LocalLegendre.RunShiftGrid
