import FromReadings
open Real MeasureTheory
open scoped FourierTransform
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1500000

/-- A direct frequency bound from any nonnegative upper bound D on the excess. -/
def directBound (d D : ℝ) :=
  let s := sin (2*π*d)
  (6*π*D + √((6*π*D)^2 + 12*π*s*D)) / s^2

lemma inverseBudget {d D : ℝ} (hd : 0 < d) (hu : d < 1/2) (p : 0 < D) :
    0 < directBound d D ∧ allowance d (directBound d D) = D := by
  let s := sin (2*π*d)
  let x := directBound d D
  have hp : 0 < s := (sharp hd hu).2.1
  have eq : x = (6*π*D + √((6*π*D)^2 + 12*π*s*D)) / s^2 := rfl
  have hx : 0 < x := by rw [eq]; positivity
  refine ⟨hx,?_⟩
  have j : x*s^2 - 6*π*D = √((6*π*D)^2 + 12*π*s*D) := by
    rw [eq,div_mul_cancel₀ _ (by positivity),add_sub_cancel_left]
  have q : (x*s^2 - 6*π*D)^2 = (6*π*D)^2 + 12*π*s*D := by
    rw [j,Real.sq_sqrt (by positivity)]
  change x^2*s^3/(12*π*(1+s*x)) = D
  rw [div_eq_iff (by positivity)]
  apply mul_left_cancel₀ hp.ne'
  linarith only [q]

/-- No accuracy search is needed. The special case D = 0 follows by testing
    all positive tolerances and using order completeness. -/
theorem directStability {f : ℝ → ℂ} (F : UnitBand f) {d D : ℝ}
    (hd : 0 < d) (hu : d < 1/2) (p : 0 ≤ D) (cap : excess d f ≤ D) :
    (∀ t : ℝ, ‖𝓕 f t - (𝓕 (window d) t) / ↑(sin (2*π*d))‖ ≤ directBound d D) ∧
    (∀ x : ℝ, ‖f x - window d x / ↑(sin (2*π*d))‖ ≤ 2*directBound d D) := by
  rcases p.eq_or_lt with p|p
  · subst D
    have all {ε : ℝ} (he : 0 < ε) : excess d f ≤ allowance d ε := by
      apply cap.trans
      have s := (sharp hd hu).2.1
      unfold allowance
      positivity
    have z : directBound d 0 = 0 := by simp [directBound]
    rw [z,mul_zero]
    constructor
    · intro t
      by_contra! gt
      have pos := half_pos gt
      exact (half_lt_self gt).not_ge ((uniformStability F hd hu pos (all pos)).1 t)
    · intro x
      by_contra! gt
      have pos := half_pos (half_pos gt)
      have b := (uniformStability F hd hu pos (all pos)).2 x
      linarith only [gt,b]
  obtain ⟨he,eq⟩ := inverseBudget hd hu p
  exact uniformStability F hd hu he (cap.trans eq.ge)

#print axioms directStability
end
end ConjectureLab.Brocard.Spill
