import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Geometric part of the concentration argument. The assumptions concern
a distribution function on a fixed neighbourhood. No global densities
or differentiability of that function are required. -/
namespace Peak
def window (F : ℝ → ℝ) (x h : ℝ) := F (x+h) - F x

/-- If intervals to the right and away from both peaks are lighter,
moving a window slightly to the right of a peak strictly loses mass. -/
theorem right_loss {F : ℝ → ℝ} {c x h a : ℝ}
    (on : window F 0 (x-c) ≤ window F c (x-c))
    (off : window F (c+h) (x-c) < window F 0 (x-c))
    (top : window F c h ≤ window F a h) : window F x h < window F a h := by
  have t := off.trans_le on
  unfold window at *
  rw [show c + h + (x - c) = x+h by linarith,show c+(x-c)=x by linarith] at t
  linarith

/-- Local comparison conditions, uniform over all sufficiently small widths. -/
structure Bounds (F : ℝ → ℝ) (a δ : ℝ) : Prop where
  separated : 3*δ < a
  left : ∀ t ≤ 0, F t = F 0
  increasing : ∀ u v, 0 ≤ u → u < v → v ≤ δ → F u < F v
  big : ∀ h, 0 < h → h ≤ δ → window F 0 h ≤ window F a h
  off : ∀ x h, 0 < h → h ≤ δ → h ≤ x → (x+h ≤ a ∨ a+h ≤ x) →
    window F x h < window F 0 h

theorem zero_left {F : ℝ → ℝ} {a δ h x : ℝ} (b : Bounds F a δ)
    (hh : 0 < h) (hs : h ≤ δ) (hx : x < 0) :
    window F x h < window F 0 h := by
  unfold window
  rw [b.left x hx.le,zero_add]
  by_cases u : x+h ≤ 0
  · rw [b.left _ u]
    linarith [b.increasing 0 h le_rfl hh hs]
  linarith [b.increasing (x+h) h (le_of_not_ge u) (by linarith) hs]

/-- All maximisers are forced to the first point or the short interval
immediately to the left of the second point. -/
theorem alternatives {F : ℝ → ℝ} {a δ h x : ℝ} (b : Bounds F a δ)
    (hh : 0 < h) (hs : h ≤ δ) (ge : window F a h ≤ window F x h) :
    x = 0 ∨ (a-h < x ∧ x ≤ a) := by
  have top := b.big h hh hs
  have sep := b.separated
  have lo : 0 ≤ x := by
    by_contra! he
    exact (zero_left b hh hs he).not_ge (top.trans ge)
  rcases lo.eq_or_lt with ex|pos
  · exact Or.inl ex.symm
  right
  constructor
  · by_contra! he
    by_cases hnear : x ≤ h
    · have small := b.off h x pos (hnear.trans hs) hnear (Or.inl (by linarith))
      apply ge.not_gt
      exact right_loss (c:=0) le_rfl (by simpa using small) top
    exact (b.off x h hh hs (le_of_not_ge hnear) (Or.inl (by linarith))).not_ge (top.trans ge)
  by_contra! he
  by_cases hnear : x ≤ a+h
  · have g : 0 < x-a := by linarith
    have h' : x-a ≤ δ := by linarith
    exact ge.not_gt (right_loss (c:=a) (b.big _ g h')
      (b.off (a+h) (x-a) g h' (by linarith) (Or.inr (by linarith))) le_rfl)
  exact (b.off x h hh hs (by linarith) (Or.inr (le_of_not_ge hnear))).not_ge (top.trans ge)

theorem overlap {F : ℝ → ℝ} {a δ h x : ℝ} (b : Bounds F a δ)
    (hh : 0 < h) (hs : h ≤ δ) (more : window F 0 h < window F a h)
    (ge : window F a h ≤ window F x h) : a-h < x ∧ x ≤ a := by
  rcases alternatives b hh hs ge with rfl|z
  · exact False.elim (more.not_ge ge)
  exact z

/-- Two disjoint translates. The iff includes both uniqueness and attainment. -/
theorem two_maxima {F : ℝ → ℝ} {a δ h : ℝ} (b : Bounds F a δ)
    (hh : 0 < h) (hs : h ≤ δ)
    (gap : ∀ x, a-δ ≤ x → x ≤ a → F x = F a)
    (translate : ∀ t, 0 < t → t ≤ δ → window F a t = window F 0 t)
    (x : ℝ) :
    window F x h ≤ window F 0 h ∧ (window F x h = window F 0 h ↔ x = 0 ∨ x = a) := by
  have eq := translate h hh hs
  have z : window F 0 h ≤ window F x h ↔ x = 0 ∨ x = a := by
    constructor
    · intro ge
      rcases alternatives b hh hs (eq.le.trans ge) with e|⟨lo,hi⟩
      · exact Or.inl e
      right
      by_contra hne
      have hl : 0 < x+h-a := by linarith
      have lt : x+h-a < h := by linarith [lt_of_le_of_ne hi hne]
      have v := translate (x+h-a) hl (lt.le.trans hs)
      have u := b.increasing _ _ hl.le lt hs
      unfold window at ge v
      rw [gap x (by linarith) hi,zero_add] at ge
      rw [show a + (x + h - a) = x+h by linarith,zero_add] at v
      linarith
    · rintro (rfl|rfl)
      · exact le_rfl
      exact eq.ge
  have e : x = 0 ∨ x = a → window F x h = window F 0 h := by
    rintro (rfl|rfl)
    · exact rfl
    exact eq
  exact ⟨le_of_not_gt (fun v => v.ne (e (z.mp v.le)).symm),
    fun g => z.mp g.ge,e⟩

#print axioms alternatives
#print axioms overlap
#print axioms two_maxima
end Peak
