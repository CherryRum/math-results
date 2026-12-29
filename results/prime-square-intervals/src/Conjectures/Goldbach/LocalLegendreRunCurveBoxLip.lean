import Conjectures.Goldbach.LocalLegendreRunCurveBoxPhase

/-! Changing one factor changes the cosine by at most the maximum slope times the displacement. -/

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

theorem vary (g : Arc l r M h v) (j : b ∈ Icc l r) (m : c ∈ Icc l r)
    (i : a ∈ Icc l r) (u : a ≤ c) :
    |tone h v b c - tone h v b a| ≤ speed l h v * ((c:ℝ)-a) := by
  obtain ⟨w,t⟩ := mem_Icc.mp j
  have p : (0:ℝ) < b := by exact_mod_cast (g.pos.trans g.low).trans w
  have xa := (mem_Icc.mp i).1
  have xc := (mem_Icc.mp m).2
  have f (x : ℝ) (e : x ∈ Set.Icc (a:ℝ) c) : HasDerivAt (angle h v b) (slope h v b x) x :=
    angle_deriv p ((show (0:ℝ) < a by exact_mod_cast (g.pos.trans g.low).trans xa).trans_le e.1) _ _
  rcases u.eq_or_lt with rfl|k
  · simp
  have o : (a:ℝ) < c := by exact_mod_cast k
  obtain ⟨x,z,s⟩ := exists_hasDerivAt_eq_slope _ _ o
    (fun x e => (f x e).continuousAt.continuousWithinAt)
    (fun x v => f x (Set.Ioo_subset_Icc_self v))
  have e := slope_bounds g (by exact_mod_cast w : (l:ℝ) ≤ b)
    (by exact_mod_cast t.trans g.high) ((show (l:ℝ) ≤ a by exact_mod_cast xa).trans z.1.le)
    (z.2.le.trans (by exact_mod_cast xc.trans g.high))
  have V := g.height
  have q : 0 ≤ slope h v b x := (by positivity : 0 ≤ v*h/(2*(M:ℝ)^3)).trans e.1
  unfold tone
  apply (Real.abs_cos_sub_cos_le ..).trans
  rw [← (eq_div_iff (sub_pos.mpr o).ne').mp s,abs_of_nonneg (mul_nonneg q (sub_nonneg.mpr o.le))]
  exact mul_le_mul_of_nonneg_right e.2 (by linarith)

theorem across (g : Arc l r M h v) (j : b ∈ Icc l r) (m : c ∈ Icc l r)
    (i : a ∈ Icc l r) (u : a ≤ b) (w : b ≤ a+B) :
    |tone h v b c - tone h v a c| ≤ speed l h v * B := by
  have s := vary g m j i u
  have e (x y : ℕ) : tone h v x y = tone h v y x := by unfold tone angle;rw [mul_comm (x:ℝ)]
  rw [e b c, e a c]
  exact s.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (by exact_mod_cast w)) (speed_pos g).le)

#print axioms vary
#print axioms across
end LocalLegendre.RunCurveBox
