import RationalCap
import OuterCap
import Readings
open Real Set MeasureTheory
open scoped FourierTransform
namespace ConjectureLab.Brocard.Spill
noncomputable section

/-- Two runs of midpoint readings in increasing spatial order, each of length n.
    The exterior beyond R costs at most 2 A/R. -/
def readingCap (n : ℕ) (h δ L R A : ℝ) (left right : ℕ → ℝ) :=
  readings n h left + readings n h right + 2*n*h*(δ+L*h/4) + 2*A/R

theorem sampledUpper {f : ℝ → ℂ} (F : UnitBand f) {d R h δ L A : ℝ}
    (hd : 0 < d) (hR : d < R) (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ A)
    (n : ℕ) (span : (n:ℝ)*h = R-d)
    (lip : ∀ x y : ℝ, |(f x).re - (f y).re| ≤ L*|x-y|)
    (tail : ∀ x : ℝ, R < |x| → (f x).re ≤ A/x^2)
    (left right : ℕ → ℝ)
    (ml : ∀ i : ℕ, i < n → |(f (-R+(i:ℝ)*h+h/2)).re-left i| ≤ δ)
    (mr : ∀ i : ℕ, i < n → |(f (d+(i:ℝ)*h+h/2)).re-right i| ≤ δ) :
    outerMass d f ≤ readingCap n h δ L R A left right := by
  have neg := midpointCap (show Continuous (fun x => (f x).re) from Complex.continuous_re.comp F.cont) lip (-R) hh hδ n left ml
  have pos := midpointCap (show Continuous (fun x => (f x).re) from Complex.continuous_re.comp F.cont) lip d hh hδ n right mr
  rw [show -R+(n:ℝ)*h = -d by linarith] at neg
  rw [show d+(n:ℝ)*h = R by linarith] at pos
  apply (outerCap F hd hR neg pos (tailCap F (hd.trans hR) ha tail)).trans
  unfold readingCap
  exact le_of_eq (by ring)

/-- The measured certificate is conditional on the band, normalization, tail,
    Lipschitz and measurement bounds. Samples by themselves do not imply them. -/
theorem sampledCertificate {f : ℝ → ℂ} (F : UnitBand f) {d R h δ L A ε : ℝ}
    (hd : 0 < d) (hu : d < 1/2) (hR : d < R) (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ A)
    (n : ℕ) (span : (n:ℝ)*h = R-d)
    (lip : ∀ x y : ℝ, |(f x).re - (f y).re| ≤ L*|x-y|)
    (tail : ∀ x : ℝ, R < |x| → (f x).re ≤ A/x^2)
    (left right : ℕ → ℝ)
    (ml : ∀ i : ℕ, i < n → |(f (-R+(i:ℝ)*h+h/2)).re-left i| ≤ δ)
    (mr : ∀ i : ℕ, i < n → |(f (d+(i:ℝ)*h+h/2)).re-right i| ≤ δ)
    (he : 0 < ε)
    (ok : readingCap n h δ L R A left right ≤ 1-2*d + safeBudget d ε) :
    (∀ t : ℝ, ‖𝓕 f t - (𝓕 (window d) t) / ↑(sin (2*π*d))‖ ≤ ε) ∧
    (∀ x : ℝ, ‖f x - window d x / ↑(sin (2*π*d))‖ ≤ 2*ε) :=
  rationalCertificate F hd hu he
    ((sampledUpper F hd hR hh hδ ha n span lip tail left right ml mr).trans ok)

#print axioms sampledUpper
#print axioms sampledCertificate
end
end ConjectureLab.Brocard.Spill
