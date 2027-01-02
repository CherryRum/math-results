import Fibres
import TwoNode
import Pair
import RecoverSignal

/-! Two adjacent intervals contribute one error budget. Pairing them cancels the
unknown central value, without a sampling inequality for the absolute derivative. -/
open Real Set MeasureTheory
open scoped FourierTransform
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1600000

variable {f : ℝ → ℂ} {d x t a B h : ℝ}

def traceGap (f : ℝ → ℂ) (t x : ℝ) :=
  ‖pulse (𝓕 f t) (𝓕 f (t-1)) t x - 1‖

lemma traceLip (_hB : 0 ≤ B) (bd : ∀ u, ‖𝓕 f u‖ ≤ B) (lt : 0 ≤ t) (ut : t ≤ 1) (a x : ℝ) :
    traceGap f t a ≤ traceGap f t x + 2*π*B*|x-a| := by
  let p := 𝓕 f t
  let q := 𝓕 f (t-1)
  have bound (v : ℂ) (hv : ‖v‖ ≤ B) (u : ℝ) :
      ‖(phase a u-phase x u)*v‖ ≤ 2*π*|u| *|x-a| *B := by
    rw [norm_mul,abs_sub_comm x a]
    exact mul_le_mul (phase_dist a x u) hv (norm_nonneg _) (by positivity)
  have eq : pulse p q t a - 1 = pulse p q t x - 1 +
      ((phase a (-t)-phase x (-t))*p + (phase a (1-t)-phase x (1-t))*q) := by
    unfold pulse
    ring
  unfold traceGap
  change ‖pulse p q t a - 1‖ ≤ ‖pulse p q t x - 1‖ + _
  rw [eq]
  apply (norm_add_le _ _).trans
  refine add_le_add le_rfl ((norm_add_le _ _).trans ?_)
  apply (add_le_add (bound p (bd t) (-t)) (bound q (bd _) (1-t))).trans
  rw [abs_neg,abs_of_nonneg lt,abs_of_nonneg (sub_nonneg.mpr ut)]
  exact le_of_eq (by ring)

lemma traceRow (F : UnitBand f) (hd : 0 < d) (hu : d < 1/2)
    (hB : 0 ≤ B) (bd : ∀ u, ‖𝓕 f u‖ ≤ B) (lt : 0 ≤ t) (ut : t ≤ 1)
    (a : ℝ) (hx : |x| ≤ 1/2) (s : ℝ)
    (hs : (s = 1 ∧ d < |x|) ∨ (s = -1 ∧ |x| < d)) :
    traceGap f t a ≤ 4*stacked d f x + 2*s*(1-(f a).re) + 6*π*B*|x-a| := by
  have sync : phase x (-t) * phase x t = 1 := by
    unfold phase
    rw [← Complex.exp_add,show ((↑(-2 * π * x * -t) : ℂ) * Complex.I +
      ↑(-2 * π * x * t) * Complex.I) = 0 by push_cast; ring,Complex.exp_zero]
  have id : traceGap f t x = ‖𝓕 f t + 𝓕 f (t-1)*side x - phase x t‖ := by
    unfold traceGap
    rw [pulseFactor, ← sync,← mul_sub,norm_mul,phase_norm,one_mul]
  have r := residual F hd hu hx lt ut s hs
  rw [← id] at r
  have est := traceLip hB bd lt ut a x
  have lf := (bandControl F.cont F.int F.cut hB bd).2 x a
  have re := (Complex.abs_re_le_norm (f x - f a)).trans lf
  rw [Complex.sub_re] at re
  rcases hs with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith only [est,r,(abs_le.mp re).1,(abs_le.mp re).2]

lemma traceBudget (F : UnitBand f) (hd : 0 < d) (hu : d < 1/2)
    (hB : 0 ≤ B) (bd : ∀ u, ‖𝓕 f u‖ ≤ B) (lt : 0 ≤ t) (ut : t ≤ 1)
    (hh : 0 < h) (hl : h ≤ d) (hr : d+h ≤ 1/2) :
    2*h*(traceGap f t d + traceGap f t (-d)) ≤ 4*excess d f + 12*π*B*h^2 := by
  obtain ⟨hw,ea⟩ := foldedExcess F hd hu
  have row {x : ℝ} := traceRow (x := x) F hd hu hB bd lt ut
  have pos := pairError (R := traceGap f t d) (p := -(2*(1-(f d).re))) (L := 6*π*B)
    hh (hw.mono_set (cellSub (a := d) (h := h) (by rwa [abs_of_pos hd])))
    (by
      intro x hx
      have ex : |x| = x := abs_of_nonneg (by linarith [hx.1])
      have b := row d (x := x) (by linarith [hx.2]) (-1) (.inr ⟨rfl,by linarith [hx.2]⟩)
      linarith only [b])
    (by
      intro x hx
      have ex : |x| = x := abs_of_nonneg (by linarith [hx.1])
      have b := row d (x := x) (by linarith [hx.2]) 1 (.inl ⟨rfl,by linarith [hx.1]⟩)
      linarith only [b])
  have neg := pairError (R := traceGap f t (-d)) (p := 2*(1-(f (-d)).re)) (L := 6*π*B)
    hh (hw.mono_set (cellSub (a := -d) (h := h) (by rwa [abs_neg,abs_of_pos hd])))
    (by
      intro x hx
      have ex : |x| = -x := abs_of_nonpos (by linarith [hx.2])
      have b := row (-d) (x := x) (by linarith [hx.1]) 1 (.inl ⟨rfl,by linarith [hx.2]⟩)
      linarith only [b])
    (by
      intro x hx
      have ex : |x| = -x := abs_of_nonpos (by linarith [hx.2])
      have b := row (-d) (x := x) (by linarith [hx.1]) (-1) (.inr ⟨rfl,by linarith [hx.1]⟩)
      linarith only [b])
  have led := cellsError hh hl hr hw (stacked_nn d f)
  rw [ea] at led
  linarith only [led,pos,neg]

#print axioms traceBudget
end
end ConjectureLab.Brocard.Spill
