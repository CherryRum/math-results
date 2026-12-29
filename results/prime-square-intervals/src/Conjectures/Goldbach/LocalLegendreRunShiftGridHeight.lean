import Conjectures.Goldbach.LocalLegendreRunShiftGridReserve

/-! A critical block forces a lower bound on the actual height, even after allowing the factor two at the dyadic edge. -/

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


theorem height (g : Regime N T i a) (w : u ∈ Set.Icc (T:ℝ) (2*T)) :
    N^(9718/10000:ℝ) ≤ u ∧ u ≤ N^(10002/10000:ℝ) := by
  have n := g.scales.base
  have p := zero_lt_one.trans_le n
  have f := g.scales.slack
  constructor
  · apply le_trans _ w.1
    by_contra! y
    have m : (2^i:ℕ) ≤ ⌊limit T⌋₊ := (mem_filter.mp g.block).2.2
    have t := (Nat.cast_le (α := ℝ) |>.mpr m).trans (Nat.floor_le
      (by unfold limit;positivity : 0 ≤ limit T))
    have e : N^a ≤ N^(1/10000:ℝ)*(N^(9718/10000:ℝ))^(51/100:ℝ) := by
      rw [←g.power,edge,Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul f (t.trans (Real.rpow_le_rpow (by positivity) y.le (by norm_num)))
        (by positivity) (by positivity)
    rw [←Real.rpow_mul p.le,← Real.rpow_add p] at e
    exact not_lt_of_ge e (Real.rpow_lt_rpow_of_exponent_lt (RunQuarter.strict g.scales)
      (by linarith [g.lo]))
  apply w.2.trans
  apply (mul_le_mul f g.scales.hi (by positivity) (by positivity)).trans
  rw [←Real.rpow_add p]
  exact Real.rpow_le_rpow_of_exponent_le n (by unfold RunQuarter.e;norm_num)

theorem low_frequency (n : RunTandem.Room N) (g : Regime N T i a)
    (v : N^(9718/10000:ℝ) ≤ u) {h : ℕ} (j : 1 ≤ h) :
    N^(2*a) * (N^(2/1000:ℝ) * N^(2*a) / (u*h)) ≤ reserve N a h := by
  have p := zero_lt_one.trans_le n.base
  have b := lt_of_lt_of_le (by positivity) v
  have t : 1 ≤ (h:ℝ) := by exact_mod_cast j
  have m : 0 < (h:ℝ) := zero_lt_one.trans_le t
  have d := (depth_est g).2.2
  have k : 4*N^(4*a+2/1000) ≤ depth N a * N^(2*a-44/1000) * N^(9718/10000:ℝ) := by
    have c : (8:ℝ) ≤ N^(1/10000:ℝ) := (by norm_num : (8:ℝ) ≤ 200).trans n.big
    have e : 8*N^(4*a+2/1000) ≤ N^(2*a-925/1000)*N^(2*a-44/1000)*N^(9718/10000:ℝ) := by
      apply (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ N^(4*a+2/1000))).trans
      rw [←Real.rpow_add p,←Real.rpow_add p,←Real.rpow_add p]
      exact Real.rpow_le_rpow_of_exponent_le n.base (by linarith)
    linarith only [e,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ N^(2*a-44/1000)))
      (by positivity : 0 ≤ N^(9718/10000:ℝ))]
  unfold reserve
  rw [←mul_div_assoc,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),
    ←Real.rpow_add p (2/1000:ℝ) (2*a),←Real.rpow_add p (2*a) (2/1000+2*a),show 2*a+(2/1000+2*a)=4*a+2/1000 by ring]
  have c := k.trans (mul_le_mul_of_nonneg_left v (by positivity))
  linarith only [mul_le_mul_of_nonneg_right c m.le,
    mul_le_mul_of_nonneg_left (by linarith : (h:ℝ)+1 ≤ 4*h)
      (by positivity : 0 ≤ N^(4*a+2/1000))]

#print axioms height
#print axioms low_frequency
end LocalLegendre.RunShiftGrid
