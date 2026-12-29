import Conjectures.Goldbach.LocalLegendreRunTandemEqual

/-! Arithmetic part of the sheared two-variable mean square. The diagonal uses the global divisor bound only once. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunTandem
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}

variable {D : ℕ}

def budget (P D : ℕ) (W T B : ℝ) :=
  (P:ℝ)^2*B*W*T + (P*(W+4*P*(1+log P))) * (4*(P:ℝ)^2*(D+1:ℝ)*(1+log ((P:ℝ)*P)))

theorem grid (h : Block S P D) (t : 0 ≤ T) (w : 0 ≤ W) (z : 0 ≤ B)
    (m : ∀ n : ℕ, 1 ≤ n → n ≤ P*P → (n.divisors.card:ℝ) ≤ B) :
    ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, cap W P a b * cap T (P*P) (a*c) (b*d) ≤
      budget P D W T B := by
  let U := 4*(P:ℝ)^2*(D+1:ℝ)*(1+log ((P:ℝ)*P))
  have p : 1 ≤ (P:ℝ) := by exact_mod_cast h.pos
  have l := log_nonneg (one_le_mul_of_one_le_of_one_le p p)
  have up : 0 ≤ U := by unfold U; positivity
  have q (a : ℕ) (i : a ∈ S) (b : ℕ) (j : b ∈ S) :
      ∑ c ∈ S, ∑ d ∈ S, cap W P a b * cap T (P*P) (a*c) (b*d) ≤
      (∑ c ∈ S, ∑ d ∈ S, cap W P a b * (if a*c=b*d then T else 0)) + fee W P a b * U := by
    simp only [←mul_sum]
    have g := cap_nn w P a b
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=S) (fun c _ =>
      sum_le_sum (s:=S) (fun d _ => min_le_right T (fee T (P*P) (a*c) (b*d))))) g).trans
    simp only [fee,sum_add_distrib]
    rw [mul_add]
    apply add_le_add (le_refl _)
    have jj := both_jumps h i j
    simp only [sum_add_distrib] at jj
    exact (mul_le_mul_of_nonneg_left jj g).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) up)
  have f := sum_le_sum (fun a i => sum_le_sum (q a i))
  simp only [sum_add_distrib,←sum_mul] at f
  exact f.trans (add_le_add (diagonal h t w z m) (mul_le_mul_of_nonneg_right (axis h w) up))

#print axioms grid
end LocalLegendre.RunTandem
