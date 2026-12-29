import RunKazeCompare
noncomputable section
namespace LocalLegendre.RunKaze
open Finset Real Filter MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {N k j i n : ℕ} {a b r A B x y z u v h C D M : ℝ}
variable {φ ψ f g : ℝ → ℝ} {S : Finset ℕ} {p w : ℕ → ℝ}

def clear (S : Finset ℕ) (p : ℕ → ℝ) (a b h : ℝ) :=
  ∀ i ∈ S, h ≤ |p i-a| ∧ h ≤ |p i-b|

def weight (S : Finset ℕ) (p w : ℕ → ℝ) (a b : ℝ) :=
  ∑ i ∈ S, if a < p i ∧ p i ≤ b then w i else 0

theorem unit (s : Shape φ h) (l : a ≤ b) (d : h ≤ |x-a|) (e : h ≤ |x-b|) :
    (∫ t in a..b, φ (t-x)) = if a < x ∧ x ≤ b then (1:ℝ) else 0 := by
  rw [intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_of_le (by linarith)]
  rw [le_abs] at d e
  have k := s.pos
  split
  next j =>
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,s.mass]
    intro v h
    apply s.support
    rw [le_abs]
    simp only [Set.mem_Ioc,not_and] at h
    by_cases u : a-x < v
    · exact Or.inl (by rcases e with _|_ <;> linarith [h u,j.2])
    exact Or.inr (by rcases d with _|_ <;> linarith [j.1])
  next j =>
    have v : ∀ t ∈ Set.Ioc (a-x) (b-x), φ t = 0 := by
      intro t w
      apply s.support
      rw [le_abs]
      by_cases g : a < x
      · have y := not_le.mp (fun e => j ⟨g,e⟩)
        exact Or.inr (by rcases e with _|_ <;> linarith [w.2])
      exact Or.inl (by rcases d with _|_ <;> linarith [w.1])
    exact setIntegral_eq_zero_of_forall_eq_zero v

theorem recover (s : Shape φ h) (l : a ≤ b) (v : clear S p a b h) (w : ℕ → ℝ) :
    (∫ t in a..b, smooth S p w φ t) = weight S p w a b := by
  have y (i : ℕ) : Continuous (fun t => w i*φ (t-p i)) :=
    continuous_const.mul (s.cont.comp (continuous_id.sub continuous_const))
  unfold smooth weight
  rw [intervalIntegral.integral_finsetSum (fun i _ => (y i).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro i e
  rw [intervalIntegral.integral_const_mul,unit s l (v i e).1 (v i e).2]
  split <;> simp

#print axioms unit
#print axioms recover
end LocalLegendre.RunKaze
