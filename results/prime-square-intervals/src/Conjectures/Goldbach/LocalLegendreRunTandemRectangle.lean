import Conjectures.Goldbach.LocalLegendreRunTandemMean

/-! A sum of squares over disjoint cells fits in the sheared domain without a factor equal to the number of cells. -/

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

def edge (W : ℝ) (j : ℕ) := (j:ℝ)*W
def slice (W : ℝ) (f : ℝ → ℝ) (j : ℕ) := ∫ t in edge W j..edge W (j+1),f t

theorem edge_step (W : ℝ) (j : ℕ) : edge W (j+1) = edge W j + W := by
  simp [edge,add_mul]

theorem slice_nn {f : ℝ → ℝ} (w : 0 ≤ W) (h : ∀ t,0 ≤ f t) (j : ℕ) :
    0 ≤ slice W f j :=
  intervalIntegral.integral_nonneg (by rw [edge_step]; linarith) (fun t _ => h t)

theorem rectangle {R : ℕ} (w : 0 ≤ W) (r : edge W R ≤ T)
    {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ t,0 ≤ f t) (hg : ∀ t,0 ≤ g t) :
    ∑ j ∈ range R, slice W f j * slice W g j ≤
      ∫ t in -T..T, ∫ v in -W..W, f (t+v)*g t := by
  let U (t : ℝ) := ∫ v in -W..W,f (t+v)*g t
  have c : Continuous U := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (cf.comp (continuous_fst.add continuous_snd)).mul (cg.comp continuous_fst)
  have e (j : ℕ) (_ : j ∈ range R) : slice W f j * slice W g j ≤ slice W U j := by
    have l : edge W j ≤ edge W (j+1) := by rw [edge_step]; linarith
    unfold slice
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on l (continuous_const.mul cg |>.intervalIntegrable ..)
      (c.intervalIntegrable ..)
    intro t h
    unfold U
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_add_left f]
    apply mul_le_mul_of_nonneg_right _ (hg t)
    obtain ⟨a,b⟩ := h
    rw [edge_step] at b
    exact intervalIntegral.integral_mono_interval (by linarith) l (by rw [edge_step]; linarith)
      (Eventually.of_forall hf) (cf.intervalIntegrable ..)
  apply (sum_le_sum e).trans
  unfold slice
  rw [intervalIntegral.sum_integral_adjacent_intervals (a:=edge W) (fun _ _ =>
    c.intervalIntegrable ..)]
  have u : edge W 0 ≤ edge W R := by simp [edge]; positivity
  have p : edge W 0 = 0 := by simp [edge]
  exact intervalIntegral.integral_mono_interval (by linarith) u r
    (Eventually.of_forall (fun t => intervalIntegral.integral_nonneg
      (by linarith : -W ≤ W) (fun v _ => mul_nonneg (hf (t+v)) (hg t)))) (c.intervalIntegrable ..)

#print axioms edge_step
#print axioms slice_nn
#print axioms rectangle
end LocalLegendre.RunTandem
