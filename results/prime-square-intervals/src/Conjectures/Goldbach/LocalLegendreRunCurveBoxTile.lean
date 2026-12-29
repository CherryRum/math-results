import Conjectures.Goldbach.LocalLegendreRunCurveBoxBoundary

/-! A uniform bound on the whole curved strip after freezing the first coordinate. -/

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

def mainCost (l M h B : ℕ) (v : ℝ) :=
  period M h v + M*(speed l h v*B) + 2*((B:ℝ)*M/l+1)

def fluct (l M h : ℕ) (v : ℝ) := 4 + 2*M*speed l h v

theorem main_nn (g : Arc l r M h v) (B : ℕ) : 0 ≤ mainCost l M h B v := by
  have t := speed_pos g
  have j := period_pos g
  unfold mainCost
  positivity

theorem fluct_nn (g : Arc l r M h v) : 0 ≤ fluct l M h v := by
  have t := speed_pos g
  unfold fluct
  positivity

theorem trim {α : Type*} [DecidableEq α] (F : α → ℝ) {X Y : Finset α} (u : X ⊆ Y) :
    (∑ i ∈ Y, if i ∈ X then F i else 0) = ∑ i ∈ X,F i := by
  rw [← sum_filter]
  congr 1
  ext a
  simp only [mem_filter]
  exact ⟨And.right,fun j => ⟨u j,j⟩⟩

variable (g : Strip l r M h e B v s X)
include g

theorem Strip.center (i : a ∈ X) (k : segment Y) (m : Y ⊆ Icc l r) :
    ∑ c ∈ Y,(rows e h X c*tone h v a c + rows e h X c*(speed l h v*B)) ≤
      (period M h v + M*(speed l h v*B))*mass e h X +
      (1+2*M*speed l h v)*error M e h s := by
  have y := g.capacity k (Nat.cast_le.mpr ((card_positive_interval m g.lp).trans g.arc.high))
  have w := g.weighted i k m
  have v := (speed_pos g.arc).le
  have t := mul_le_mul_of_nonneg_right y (mul_nonneg v (Nat.cast_nonneg B))
  have a : (B:ℝ) ≤ M := by exact_mod_cast (g.length.trans g.arc.ends).trans g.arc.high
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a v) g.err_nn
  rw [sum_add_distrib,←sum_mul]
  linarith only [z,t,w]

theorem Strip.tile_bound (x : X.Nonempty) :
    tile X l r h e v ≤ mainCost l M h B v*(2*s*B/l) + fluct l M h v * error M e h s := by
  obtain ⟨a,b,i,j,_,w⟩ := endpoints g.contig x
  have q := sum_le_sum (s := Icc l r) (fun _ k => g.boundary i w k)
  have sub (n : ℕ) : rim l r a b h n ⊆ Icc l r := filter_subset ..
  have z : core l r a b e h ⊆ Icc l r := filter_subset ..
  rw [sum_add_distrib,sum_add_distrib,trim _ z,trim _ (sub _),trim _ (sub _)] at q
  unfold tile
  rw [sum_comm]
  apply q.trans
  have m : b ≤ a+B := (spread g.contig i j).le.trans (Nat.add_le_add_left g.small a)
  have d (n : ℕ) := g.capacity (rim_segment l r a b h n)
    (rim_bound n g.lp (mem_Icc.mp (g.sub i)).1 m g.arc.high)
  have t := g.center i (core_segment l r a b e h) z
  apply le_trans _ (add_le_add_left
    (mul_le_mul_of_nonneg_left g.mean_bound (main_nn g.arc B)) _)
  unfold mainCost fluct
  linarith only [t,d (e*l),d (e*r+1),g.err_nn]

#print axioms main_nn
#print axioms fluct_nn
#print axioms trim
#print axioms Strip.center
#print axioms Strip.tile_bound
end LocalLegendre.RunCurveBox
