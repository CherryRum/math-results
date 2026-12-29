import Conjectures.Goldbach.LocalLegendreRunQuarterCosts

/-! Balance detector length at absolute height T against the diameter of a translated window. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunQuarter
set_option maxHeartbeats 2500000


def e : ℝ := 1/100000
def width (N : ℝ) : ℝ := N^(741/1000:ℝ)

structure Scales (N T : ℝ) : Prop where
  base : 1 ≤ N
  slack : 2 ≤ N^(1/10000:ℝ)
  lo : width N ≤ T
  hi : T ≤ N^(1+e)

theorem width_one {N : ℝ} (h : 1 ≤ N) : 1 ≤ width N :=
  Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 741/1000)

theorem strict {N T : ℝ} (h : Scales N T) : 1 < N := by
  apply lt_of_le_of_ne h.base
  rintro rfl
  have z := h.slack
  norm_num at z

theorem block_scale {N T M : ℝ} (h : Scales N T)
    (l : T^(1/10000:ℝ) ≤ M) (r : M ≤ 2*T^(51/100:ℝ)) :
    ∃ a : ℝ, 1/20000 ≤ a ∧ a ≤ 511/1000 ∧ M=N^a := by
  have n := strict h
  have np := zero_lt_one.trans n
  have low : N^(1/20000:ℝ) ≤ M := by
    apply le_trans _ ((Real.rpow_le_rpow (by unfold width; positivity) h.lo
      (by norm_num : (0:ℝ) ≤ 1/10000)).trans l)
    unfold width
    rw [← Real.rpow_mul np.le]
    exact Real.rpow_le_rpow_of_exponent_le n.le (by norm_num)
  have upp : M ≤ N^(511/1000:ℝ) := by
    have t := (width_one n.le).trans h.lo
    apply r.trans
    apply (mul_le_mul h.slack (Real.rpow_le_rpow (zero_le_one.trans t) h.hi
      (by norm_num : (0:ℝ) ≤ 51/100)) (by positivity) (by positivity)).trans
    rw [←Real.rpow_mul np.le,←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n.le (by unfold e;norm_num)
  have mp := (Real.rpow_pos_of_pos np _).trans_le low
  have eq : M = N^(log M/log N) := by
    rw [Real.rpow_def_of_pos np,mul_div_cancel₀ _ (Real.log_pos n).ne',Real.exp_log mp]
  refine ⟨_,?_,?_,eq⟩
  · have y := Real.log_le_log (by positivity) low
    rw [Real.log_rpow np] at y
    exact (le_div_iff₀ (Real.log_pos n)).mpr y
  · have y := Real.log_le_log mp upp
    rw [Real.log_rpow np] at y
    exact (div_le_iff₀ (Real.log_pos n)).mpr y

#print axioms width_one
#print axioms strict
#print axioms block_scale
end LocalLegendre.RunQuarter
