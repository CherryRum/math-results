import TraceBound
open Real Set MeasureTheory
open scoped FourierTransform
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1600000

variable {f : ℝ → ℂ} {d t h B ε : ℝ}

def spectrumError (f : ℝ → ℂ) (d t : ℝ) :=
  𝓕 f t - (𝓕 (window d) t) / ↑(sin (2*π*d))

lemma traceIdentity (f : ℝ → ℂ) (hd : 0 < d) (hu : d < 1/2)
    (lt : 0 ≤ t) (ut : t ≤ 1) {x : ℝ} (hx : x = d ∨ x = -d) :
    ‖pulse (spectrumError f d t) (spectrumError f d (t-1)) t x‖ = traceGap f t x := by
  have sw : (↑(sin (2*π*d)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sharp hd hu).2.1.ne'
  have e : pulse (spectrumError f d t) (spectrumError f d (t-1)) t x =
      pulse (𝓕 f t) (𝓕 f (t-1)) t x -
        pulse (𝓕 (window d) t) (𝓕 (window d) (t-1)) t x / ↑(sin (2*π*d)) := by
    unfold pulse spectrumError
    ring
  rw [e,pulse_window hd hu lt ut hx,div_self sw]
  rfl

theorem gridControl (F : UnitBand f) (hd : 0 < d) (hu : d < 1/2)
    (hB : 0 ≤ B) (bd : ∀ u, ‖𝓕 f u‖ ≤ B)
    (hh : 0 < h) (hl : h ≤ d) (hr : d+h ≤ 1/2) (u : ℝ) :
    h*sin (2*π*d)*‖spectrumError f d u‖ ≤ excess d f + 3*π*B*h^2 := by
  have hs := (sharp hd hu).2.1
  have joint (t : ℝ) (lt : 0 ≤ t) (ut : t ≤ 1) :
      h*sin (2*π*d)*max ‖spectrumError f d t‖ ‖spectrumError f d (t-1)‖ ≤
        excess d f + 3*π*B*h^2 := by
    have v := nodeSolve (t := t) hd hu (spectrumError f d t) (spectrumError f d (t-1))
    rw [traceIdentity f hd hu lt ut (.inl rfl),traceIdentity f hd hu lt ut (.inr rfl)] at v
    have e := traceBudget F hd hu hB bd lt ut hh hl hr
    linarith only [mul_le_mul_of_nonneg_left v hh.le,e]
  have hp : 0 ≤ h*sin (2*π*d) := by positivity
  by_cases cut : 1 ≤ |u|
  · rw [spectrumError,F.cut _ cut,(sharp hd hu).2.2.1 _ cut,zero_div,sub_zero,norm_zero]
    exact (mul_le_mul_of_nonneg_left ((norm_nonneg _).trans (le_max_left _ _)) hp).trans
      (joint 0 le_rfl zero_le_one)
  have a := abs_lt.mp (lt_of_not_ge cut)
  rcases le_total 0 u with y|y
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hp).trans (joint u y a.2.le)
  · have b := joint (u+1) (by linarith) (by linarith)
    rw [add_sub_cancel_right] at b
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hp).trans b

/-- An adjustable certificate. No norm or derivative of the input needs to be
    supplied by the user. -/
theorem gridCertificate (F : UnitBand f) (hd : 0 < d) (hu : d < 1/2)
    (hh : 0 < h) (hl : h ≤ d) (hr : d+h ≤ 1/2)
    (small : 3*π*h < sin (2*π*d)) (he : 0 ≤ ε)
    (enough : excess d f + 3*π*(1/sin (2*π*d) + ε)*h^2 ≤ h*sin (2*π*d)*ε) :
    (∀ t : ℝ, ‖spectrumError f d t‖ ≤ ε) ∧
    (∀ x : ℝ, ‖f x - window d x / ↑(sin (2*π*d))‖ ≤ 2*ε) := by
  obtain ⟨u,bd⟩ := peakExists F.int F.cut
  have gc := gridControl F hd hu (norm_nonneg _) bd hh hl hr
  have p := (sharp hd hu).2.1
  have peak : ‖𝓕 f u‖ ≤ 1/sin (2*π*d) + ε := by
    have n : ‖𝓕 f u‖ ≤ ‖spectrumError f d u‖ + 1/sin (2*π*d) := by
      have v := norm_add_le (spectrumError f d u) ((𝓕 (window d) u)/↑(sin (2*π*d)))
      rw [spectrumError,sub_add_cancel] at v
      exact v.trans (add_le_add le_rfl (referenceBound hd hu u))
    apply le_of_mul_le_mul_left _ (mul_pos hh (sub_pos.mpr small))
    linarith only [gc u,enough,mul_le_mul_of_nonneg_left n (mul_pos hh p).le]
  have all (t : ℝ) : ‖spectrumError f d t‖ ≤ ε := by
    apply le_of_mul_le_mul_left _ (mul_pos hh p)
    have pc := mul_le_mul_of_nonneg_left peak (show 0 ≤ 3*π*h^2 by positivity)
    linarith only [gc t,pc,enough]
  exact ⟨all,recoverSignal F.cont F.int F.cut hd hu he all⟩

def allowance (d ε : ℝ) :=
  ε^2 * sin (2*π*d)^3 / (12*π*(1+sin (2*π*d)*ε))

/-- Explicit uniform stability, with the radius and requested accuracy as the
    only inputs to the admissible excess. -/
theorem uniformStability (F : UnitBand f) (hd : 0 < d) (hu : d < 1/2)
    (he : 0 < ε) (hD : excess d f ≤ allowance d ε) :
    (∀ t : ℝ, ‖𝓕 f t - (𝓕 (window d) t) / ↑(sin (2*π*d))‖ ≤ ε) ∧
    (∀ x : ℝ, ‖f x - window d x / ↑(sin (2*π*d))‖ ≤ 2*ε) := by
  let s := sin (2*π*d)
  have ps : 0 < s := (sharp hd hu).2.1
  let h := ε*s^2 / (6*π*(1+s*ε))
  have hp : 0 < h := by unfold h; positivity
  have narrow : 6*π*h < s := by
    unfold h
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith [mul_pos pi_pos ps]
  have hl : h ≤ d := by
    have hh : s ≤ 2*π*d := sin_le (by positivity)
    nlinarith [pi_pos]
  have hr : d+h ≤ 1/2 := by
    have hh : s ≤ π-2*π*d := by
      unfold s
      rw [← sin_pi_sub (2*π*d)]
      exact sin_le (by nlinarith [pi_pos])
    nlinarith [pi_pos]
  apply gridCertificate F hd hu hp hl hr (by change 3*π*h < s; nlinarith [pi_pos]) he.le
  apply (add_le_add hD le_rfl).trans
  apply le_of_eq
  change ε^2*s^3/(12*π*(1+s*ε)) + 3*π*(1/s+ε)*h^2 = h*s*ε
  unfold h
  field_simp
  ring

#print axioms gridCertificate
#print axioms uniformStability
end
end ConjectureLab.Brocard.Spill
