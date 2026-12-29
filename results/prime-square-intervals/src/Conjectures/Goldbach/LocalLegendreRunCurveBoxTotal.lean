import Conjectures.Goldbach.LocalLegendreRunCurveBoxTile
import Conjectures.Goldbach.LocalLegendreRunCurveBoxCut
import Conjectures.Goldbach.LocalLegendreRunCurveBoxGcd

/-! Sum the strip bound over moduli, retaining the mean saving from the gcd. -/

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

variable {l r h e q A B a b c D M : ℕ} {X Y : Finset ℕ} {v s : ℝ}

structure Frame (l r M h B : ℕ) (v s : ℝ) : Prop where
  arc : Arc l r M h v
  smooth : Smooth M s
  stride : h ≤ B
  length : B ≤ l

def totalCost (l M h B : ℕ) (v s : ℝ) :=
  mainCost l M h B v * (2*s*B/l)*M +
    fluct l M h v*(10*s^6*Real.sqrt M*M)

variable (g : Frame l r M h B v s)
include g

theorem Frame.one_strip (f : segment X) (j : X ⊆ Icc l r) (u : X.card ≤ B) :
    ∑ e ∈ Icc l r, tile X l r h e v ≤ totalCost l M h B v s := by
  have sn := zero_le_one.trans g.smooth.one
  have t := main_nn g.arc B
  have y := fluct_nn g.arc
  unfold totalCost
  rcases X.eq_empty_or_nonempty with i|i
  · simp only [tile,i,sum_empty,sum_const_zero]
    positivity
  have w (e : ℕ) (m : e ∈ Icc l r) : Strip l r M h e B v s X :=
    ⟨g.arc,g.smooth,m,g.stride,g.length,j,f,u⟩
  apply (sum_le_sum (fun e m => (w e m).tile_bound i)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  apply add_le_add
  · rw [mul_comm]
    have p := g.arc.pos.trans g.arc.low
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((card_positive_interval (show Icc l r ⊆ Icc l r from fun _ h => h) p).trans g.arc.high)) (by positivity)
  apply mul_le_mul_of_nonneg_left _ y
  have x := (g.arc.low.trans g.arc.ends).trans g.arc.high
  have b := paid_gcd g.smooth x (g.arc.pos.trans g.arc.low) g.arc.high g.arc.pos
  unfold error
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left b sn).trans_eq (by ring)

def oneSide (l r h : ℕ) (v : ℝ) := ∑ e ∈ Icc l r,tile (Icc l r) l r h e v

theorem Frame.all_strips :
    oneSide l r h v ≤ (2*M/(B:ℝ))*totalCost l M h B v s := by
  have p := g.arc.pos.trans g.stride
  have x := (g.length.trans g.arc.ends).trans g.arc.high
  have id (e : ℕ) : tile (Icc l r) l r h e v =
      ∑ k ∈ range (r/B+1),tile (band l r B k) l r h e v :=
    cut_sum _ l r B
  unfold oneSide
  simp_rw [id]
  rw [sum_comm]
  have w := sum_le_card_nsmul (range (r/B+1))
    (fun k => ∑ e ∈ Icc l r,tile (band l r B k) l r h e v)
    (totalCost l M h B v s) (fun k _ => g.one_strip (cut l r p k).1 (filter_subset ..) (cut l r p k).2)
  rw [nsmul_eq_mul] at w
  apply w.trans
  apply mul_le_mul_of_nonneg_right (cut_count p x g.arc.high)
  have sn := zero_le_one.trans g.smooth.one
  have t := main_nn g.arc B
  have y := fluct_nn g.arc
  unfold totalCost
  positivity

#print axioms Frame.one_strip
#print axioms Frame.all_strips
end LocalLegendre.RunCurveBox
