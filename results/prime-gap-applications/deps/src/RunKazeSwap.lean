import RunKazeSmooth
noncomputable section
namespace LocalLegendre.RunKaze
open Finset Real Filter MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {N k j i n : ℕ} {a b r A B x y z u v h C D M : ℝ}
variable {φ ψ f g : ℝ → ℝ} {S : Finset ℕ} {p w : ℕ → ℝ}

def average (ψ : ℝ → ℝ) (B : ℝ) (f : ℝ → ℝ) (a b : ℝ) :=
  ∫ v in Set.Ioc (-B) B, ψ v * ∫ t in a-v..b-v, f t

theorem swap (s : Shape ψ B) (c : Continuous f) (l : a ≤ b) :
    average ψ B f a b = ∫ t in Set.Ioc a b, ∫ v in Set.Ioc (-B) B, ψ v * f (t-v) := by
  let F := fun v t : ℝ => ψ v * f (t-v)
  have h : Continuous (Function.uncurry F) :=
    (s.cont.comp continuous_fst).mul (c.comp (continuous_snd.sub continuous_fst))
  have k : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (-B) B)).prod (volume.restrict (Set.Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  refine Eq.trans ?_ (integral_integral_swap k)
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  dsimp only
  rw [integral_const_mul,← intervalIntegral.integral_of_le l,
    intervalIntegral.integral_comp_sub_right]

theorem cross (s : Shape φ A) (t : Shape ψ B) (l : a ≤ b) (S : Finset ℕ) (p w : ℕ → ℝ) :
    average ψ B (smooth S p w φ) a b = average φ A (smooth S p w ψ) a b := by
  rw [swap t (smooth_cont s.cont S p w) l,swap s (smooth_cont t.cont S p w) l]
  exact integral_congr_ae (Eventually.of_forall fun x => commute s t x S p w)

theorem sliding (c : Continuous f) (a b : ℝ) :
    Continuous (fun v => ∫ t in a-v..b-v, f t) := by
  have h := intervalIntegral.continuous_primitive (μ:=volume) c.intervalIntegrable 0
  have e : (fun v => ∫ t in a-v..b-v, f t) =
      fun v => (∫ t in (0:ℝ)..b-v, f t) - ∫ t in (0:ℝ)..a-v, f t := by
    funext v
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _))
  rw [e]
  exact (h.comp (continuous_const.sub continuous_id)).sub (h.comp (continuous_const.sub continuous_id))

#print axioms swap
#print axioms cross
#print axioms sliding
end LocalLegendre.RunKaze
