import Conjectures.Goldbach.LocalLegendreRunCurveBoxWidths
import Conjectures.Goldbach.LocalLegendreRunCurveBoxInvoice

/-! A common derivative bound for every positive shift in the required range. -/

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

theorem square_edge (g : Regime N T i a) : (edge i:ℝ)^2 = N^(2*a) := by
  rw [g.power,sq,←Real.rpow_add (zero_lt_one.trans_le g.scales.base),two_mul]

theorem velocity (n : Room N) (g : Regime N T i a)
    (m : 2^i ≤ l*smallX T) (p : 1 ≤ l) (y : 0 < v) (k : h ≤ depth N a) :
    (edge i:ℝ)*speed l h v ≤ slack N^9*variation N a v := by
  have t := n.big
  have b : 0 < (edge i:ℝ) := by unfold edge; positivity
  have q : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l from p)
  have d : (edge i:ℝ)^3 ≤ slack N^9*l^3 := by
    apply (pow_le_pow_left₀ (by positivity) (floor_edge n g m) 3).trans_eq
    ring
  unfold speed variation
  rw [←square_edge g]
  calc
    _ = (edge i:ℝ)^3 * (v*h) / (l^3*(edge i:ℝ)^2) := by field_simp
    _ ≤ slack N^9*l^3 * (v*depth N a) / (l^3*(edge i:ℝ)^2) := by gcongr
    _ = slack N^9 * (v*depth N a/(edge i:ℝ)^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem unit_step (n : Room N) (g : Regime N T i a) (y : v ≤ N^(10002/10000:ℝ)) :
    slack N^9*variation N a v ≤ (edge i:ℝ) := by
  have p := zero_lt_one.trans_le n.base
  have t := n.big
  calc
    _ ≤ slack N^9*(2*N^(752/10000:ℝ)) :=
      mul_le_mul_of_nonneg_left (RunShiftGrid.upper g y) (by positivity)
    _ ≤ slack N^9*(slack N*N^(752/10000:ℝ)) := by gcongr;linarith only [t]
    _ = slack N^10*N^(752/10000:ℝ) := by ring
    _ ≤ _ := by
      rw [g.power,slack_pow n,←Real.rpow_add p]
      exact Real.rpow_le_rpow_of_exponent_le n.base (by norm_num;linarith [g.lo])

theorem priced (n : Room N) (g : Regime N T i a) (w : v ∈ Set.Icc (T:ℝ) (2*T))
    (p : 1 ≤ l) (m : 2^i ≤ l*smallX T) (j : l ≤ r) (t : r ≤ edge i)
    (b : 1 ≤ h) (k : h ≤ depth N a) :
    Budget l r (edge i) h (width N a) v (slack N) (variation N a v) (ratio N) := by
  have np := zero_lt_one.trans_le n.base
  obtain ⟨lo,hi⟩ := RunShiftGrid.height g w
  have y : 0 < v := lt_of_lt_of_le (by positivity) lo
  have d := velocity n g m p y k
  have e : speed l h v ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < (edge i:ℝ) by unfold edge;positivity)
    rw [mul_one]
    exact d.trans (unit_step n g hi)
  obtain ⟨c,x,z⟩ := width_bounds n g
  have u := fit n g m
  exact ⟨⟨⟨b,(k.trans c).trans u,j,t,y,e⟩,smooth_edge n g,k.trans c,u⟩,n.big,
    le_add_of_nonneg_right (by positivity),floor_edge n g m,d,by unfold ratio;positivity,x,z⟩

#print axioms square_edge
#print axioms velocity
#print axioms unit_step
#print axioms priced
end LocalLegendre.RunCurveBox
