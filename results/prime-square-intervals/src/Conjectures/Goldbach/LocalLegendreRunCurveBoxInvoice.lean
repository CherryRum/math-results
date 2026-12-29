import Conjectures.Goldbach.LocalLegendreRunCurveBoxPricing

/-! Normalize the three terms of the finite estimate in the same scale as the zero count. -/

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
variable {V Q : ℝ}

variable (g : Budget l r M h B v s V Q)
include g

theorem Budget.first_part :
    2*(2*M/(B:ℝ)) * (mainCost l M h B v * (2*s*B/l)*M) ≤
      s^20*M^2*((M:ℝ)^2/(v*h)) + s^20*M^2*V*Q⁻¹ := by
  have f := g.frame
  have x := f.smooth.one
  have y := g.one
  have j : 0 < B := f.arc.pos.trans f.stride
  have p : 0 < (l:ℝ) := by exact_mod_cast show 0 < l from f.arc.pos.trans f.arc.low
  have t := f.arc.height
  have w := g.positive
  have a := main_nn f.arc B
  have c := (div_le_iff₀ p).mpr g.short
  have b : (B:ℝ) ≤ M*Q⁻¹ := by rw [←div_eq_mul_inv];exact (le_div_iff₀ w).mpr g.low
  calc
    _ = 8*s*((M:ℝ)/l)*M*mainCost l M h B v := by field_simp;ring
    _ ≤ 8*s*s^3*M*(period M h v + 5*s^9*V*B) := by
      have main := g.main
      gcongr
    _ = 256*s^4*M^2*((M:ℝ)^2/(v*h)) + 40*s^13*M*V*B := by unfold period; ring
    _ ≤ s^20*M^2*((M:ℝ)^2/(v*h)) + s^20*M*V*(M*Q⁻¹) := by
      obtain ⟨z,u,_⟩ := g.coeffs
      gcongr
    _ = _ := by ring

theorem Budget.last_part :
    2*(2*M/(B:ℝ)) * (fluct l M h v * (10*s^6*Real.sqrt M*M)) ≤
      s^20*M^2*V*(Q*(Real.sqrt M)⁻¹) := by
  have f := g.frame
  have x := f.smooth.one
  have y := g.one
  have j : 0 < B := f.arc.pos.trans f.stride
  have t : 0 < M := (f.arc.pos.trans f.arc.low).trans (f.arc.ends.trans f.arc.high)
  have w := g.positive
  have a := fluct_nn f.arc
  have c : (M:ℝ)/B ≤ 2*Q := by
    rw [div_le_iff₀ (by positivity : 0 < (B:ℝ))]
    linarith only [g.high]
  calc
    _ = 4*((M:ℝ)/B)*(fluct l M h v*(10*s^6*Real.sqrt M*M)) := by ring
    _ ≤ 4*(2*Q)*(6*s^9*V*(10*s^6*Real.sqrt M*M)) := by
      have second := g.second
      gcongr
    _ = 480*s^15*V*Q*Real.sqrt M*M := by ring
    _ ≤ s^20*V*Q*Real.sqrt M*M := by
      have u := g.coeffs.2.2
      gcongr
    _ = _ := by
      rw [←div_eq_mul_inv,←mul_div_assoc,eq_div_iff (by positivity : Real.sqrt M ≠ 0)]
      linear_combination s^20*V*Q*M*Real.sq_sqrt (Nat.cast_nonneg M)

theorem Budget.sum_cost :
    2*(2*M/(B:ℝ))*totalCost l M h B v s ≤
    (M:ℝ)^2*(s^20*M^2/(v*h) + s^20*V*(Q⁻¹ + Q*(Real.sqrt M)⁻¹)) := by
  rw [totalCost,mul_add]
  apply (add_le_add g.first_part g.last_part).trans_eq
  ring

#print axioms Budget.first_part
#print axioms Budget.last_part
#print axioms Budget.sum_cost
end LocalLegendre.RunCurveBox
