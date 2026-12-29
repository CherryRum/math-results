import RunKazeSwap
noncomputable section
namespace LocalLegendre.RunKaze
open Finset Real Filter MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {N k j i n : ℕ} {a b r A B x y z u v h C D M : ℝ}
variable {φ ψ f g : ℝ → ℝ} {S : Finset ℕ} {p w : ℕ → ℝ}

def Close (f : ℝ → ℝ) (a b h r M : ℝ) := ∀ t ∈ Set.Icc (a-h) (b+h), |f t-r| ≤ M

theorem moved (c : Continuous f) (m : 0 ≤ M) (d : Close f a b h r M)
    (e : |v| ≤ h) (j : a ≤ x) (k : x ≤ b) :
    |(∫ t in x-v..x, f t) - v*r| ≤ M*h := by
  have z : |∫ t in x-v..x, f t-r| ≤ M*|x-(x-v)| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t u
    rw [Real.norm_eq_abs]
    apply d
    rw [Set.mem_uIoc] at u
    obtain ⟨l,s⟩ := abs_le.mp e
    rcases u with ⟨u,w⟩|⟨u,w⟩ <;> constructor <;> linarith
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,show x-(x-v)=v by ring] at z
  exact z.trans (mul_le_mul_of_nonneg_left e m)

theorem translate_bound (c : Continuous f) (m : 0 ≤ M) (d : Close f a b h r M)
    (e : |v| ≤ h) (l : a ≤ b) :
    |(∫ t in a-v..b-v, f t) - ∫ t in a..b, f t| ≤ 2*M*h := by
  obtain ⟨a₁,a₂⟩ := abs_le.mp (moved c m d e (le_refl a) l)
  obtain ⟨b₁,b₂⟩ := abs_le.mp (moved c m d e l (le_refl b))
  have u := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ:=volume) (a-v) (b-v)) (c.intervalIntegrable _ b)
  have w := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ:=volume) (a-v) a) (c.intervalIntegrable _ b)
  rw [abs_le]
  constructor <;> linarith only [a₁,a₂,b₁,b₂,u,w]

#print axioms moved
#print axioms translate_bound
end LocalLegendre.RunKaze
