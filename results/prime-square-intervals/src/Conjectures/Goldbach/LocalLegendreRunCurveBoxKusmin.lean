import Conjectures.Goldbach.LocalLegendreRunCurveBoxPhase
import Conjectures.Goldbach.LocalLegendreRunCurveBoxSegment

/-! The unweighted sum over any segment of the second coordinate has size at most 32 M³/(vh). -/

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

open AnalyticNumberTheory.ExponentialSums

theorem first_test (g : Arc l r M h v) (i : b ∈ Icc l r)
    (k : segment Y) (m : Y ⊆ Icc l r) :
    |∑ c ∈ Y, tone h v b c| ≤ period M h v := by
  rcases Y.eq_empty_or_nonempty with z|z
  · rw [z,sum_empty,abs_zero];exact (period_pos g).le
  obtain ⟨L,R,j,f,u,w⟩ := endpoints k z
  obtain ⟨s,t⟩ := mem_Icc.mp i
  have p : (0:ℝ) < b := by exact_mod_cast (g.pos.trans g.low).trans s
  have a : (0:ℝ) < L := by exact_mod_cast (g.pos.trans g.low).trans (mem_Icc.mp (m j)).1
  have q := g.height
  have e : (0:ℝ) < h := by exact_mod_cast g.pos
  have lM : (0:ℝ) < M := by exact_mod_cast ((g.pos.trans g.low).trans g.ends).trans g.high
  let F := fun x : ℝ => angle h v b x / (2*π)
  let G := fun x : ℝ => slope h v b x / (2*π)
  let d := v*h/(16*(M:ℝ)^3)
  have dp : 0 < d := by unfold d;positivity
  have der (x : ℝ) (j : x ∈ Set.Icc (L:ℝ) R) : HasDerivAt F (G x) x :=
    (angle_deriv p (a.trans_le j.1) h v).div_const _
  have ant : AntitoneOn G (Set.Icc (L:ℝ) R) :=
    fun _ e _ y o => div_le_div_of_nonneg_right
      (slope_anti p h q (a.trans_le e.1) (a.trans_le y.1) o) (by positivity)
  have bd (x : ℝ) (z : x ∈ Set.Icc (L:ℝ) R) : d ≤ G x ∧ G x ≤ 1/2 := by
    have E := slope_bounds g (by exact_mod_cast s : (l:ℝ) ≤ b)
      (by exact_mod_cast t.trans g.high)
      ((show (l:ℝ) ≤ L by exact_mod_cast (mem_Icc.mp (m j)).1).trans z.1)
      (z.2.trans (by exact_mod_cast (mem_Icc.mp (m f)).2.trans g.high))
    constructor
    · unfold G d
      apply le_trans _ (div_le_div_of_nonneg_right E.1 (by positivity : (0:ℝ) ≤ 2*π))
      field_simp
      nlinarith [Real.pi_lt_four]
    unfold G
    rw [div_le_iff₀ (by positivity : 0 < 2*π)]
    linarith only [E.2,g.step,Real.pi_gt_three]
  have d1 := bd L ⟨le_rfl,by exact_mod_cast u⟩
  have est := vanDerCorput_first_deriv_mod_one (m := 0) u dp (d1.1.trans d1.2) der
    (Or.inr ant) (fun x i => by
      obtain ⟨b,c⟩ := bd x i
      push_cast
      constructor <;> linarith)
  have val (n : ℕ) :
      (Complex.exp (2 * (π:ℂ) * (F n:ℂ) * Complex.I)).re = tone h v b n := by
    rw [show (2:ℂ) * π * (F n:ℂ) = (angle h v b n:ℂ) by
      unfold F
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]]
    exact Complex.exp_ofReal_mul_I_re _
  rw [w]
  simp_rw [←val]
  rw [←Complex.re_sum]
  apply ((Complex.abs_re_le_norm _).trans est).trans
  unfold period d
  exact le_of_eq (by field_simp;ring)

#print axioms first_test
end LocalLegendre.RunCurveBox
