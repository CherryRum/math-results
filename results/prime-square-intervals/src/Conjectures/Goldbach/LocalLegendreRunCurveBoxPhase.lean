import Conjectures.Goldbach.LocalLegendreRunShiftGridGap
import AnalyticNumberTheory.ExponentialSums.VanDerCorput

/-! The logarithmic product phase, oriented so the derivative in either coordinate is positive. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunCurveBox
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {l r h e g q A B a b c D M : ℕ} {X Y : Finset ℕ} {v s : ℝ}

def speed (l h : ℕ) (v : ℝ) := v*h/(l:ℝ)^3
def period (M h : ℕ) (v : ℝ) := 32*(M:ℝ)^3/(v*h)
def angle (h : ℕ) (v x y : ℝ) := v * (log (x*y) - log (x*y+h))
def slope (h : ℕ) (v x y : ℝ) := v*h/(y*(x*y+h))
def tone (h : ℕ) (v : ℝ) (b c : ℕ) := Real.cos (angle h v b c)

structure Arc (l r M h : ℕ) (v : ℝ) : Prop where
  pos : 1 ≤ h
  low : h ≤ l
  ends : l ≤ r
  high : r ≤ M
  height : 0 < v
  step : speed l h v ≤ 1

theorem speed_pos (g : Arc l r M h v) : 0 < speed l h v := by
  have v := g.height
  have t : 0 < l := g.pos.trans g.low
  have b : 0 < h := g.pos
  unfold speed
  positivity

theorem period_pos (g : Arc l r M h v) : 0 < period M h v := by
  have u := g.height
  have w : 0 < M := ((g.pos.trans g.low).trans g.ends).trans g.high
  have b : 0 < h := g.pos
  unfold period
  positivity

theorem angle_deriv {x y : ℝ} (a : 0 < x) (b : 0 < y) (h : ℕ) (v : ℝ) :
    HasDerivAt (angle h v x) (slope h v x y) y := by
  have j := (hasDerivAt_id' y).const_mul x
  have g := (j.log (by dsimp;positivity)).sub ((j.add_const (h:ℝ)).log (by dsimp;positivity))
  convert g.const_mul v using 1 <;> try rfl
  unfold slope
  field_simp
  ring

theorem slope_anti {x : ℝ} (a : 0 < x) (h : ℕ) (u : 0 < v) :
    AntitoneOn (slope h v x) (Set.Ioi (0:ℝ)) := by
  intro y p z _ j
  change 0 < y at p
  unfold slope
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul j (by gcongr) (by positivity) (by linarith)

theorem slope_bounds (g : Arc l r M h v) {x y : ℝ} (i : l ≤ x) (j : x ≤ M)
    (k : l ≤ y) (m : y ≤ M) :
    v*h/(2*(M:ℝ)^3) ≤ slope h v x y ∧ slope h v x y ≤ speed l h v := by
  have u := g.height
  have z : (1:ℝ) ≤ h := by exact_mod_cast g.pos
  have t : (h:ℝ) ≤ l := by exact_mod_cast g.low
  have b : 0 < x := by linarith
  have c : 0 < y := by linarith
  have w : (0:ℝ) < l := by linarith
  unfold slope speed
  constructor
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply (mul_le_mul m (add_le_add (mul_le_mul j m c.le (by positivity)) (t.trans (i.trans j)))
      (by positivity) (by positivity)).trans
    have q : 1 ≤ (M:ℝ) := z.trans (t.trans (i.trans j))
    nlinarith [mul_le_mul_of_nonneg_left q (sq_nonneg (M:ℝ))]
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [pow_succ,sq,mul_comm]
    exact mul_le_mul k ((mul_le_mul i k w.le b.le).trans (le_add_of_nonneg_right (by positivity)))
      (by positivity) c.le

#print axioms speed_pos
#print axioms period_pos
#print axioms angle_deriv
#print axioms slope_anti
#print axioms slope_bounds
end LocalLegendre.RunCurveBox
