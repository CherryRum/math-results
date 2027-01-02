import FromReadings
open Real Set MeasureTheory
open scoped FourierTransform
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 2000000

/-- A linear sampling cost depending on the unknown spectral peak can be
    absorbed if its slope is smaller than the specified threshold. -/
theorem absorbPeak {f : ℝ → ℂ} (F : UnitBand f) {d ε m Q : ℝ}
    (hd : 0 < d) (hu : d < 1/2) (he : 0 < ε) (hm : 0 ≤ m)
    (cost : ∀ B : ℝ, 0 ≤ B → (∀ t, ‖𝓕 f t‖ ≤ B) → outerMass d f ≤ Q + m*B)
    (fine : m*ε < allowance d ε)
    (cap : Q + m*(1/sin (2*π*d)+ε) ≤ 1-2*d + allowance d ε) :
    outerMass d f ≤ Q + m*(1/sin (2*π*d)+ε) := by
  obtain ⟨u,bd⟩ := peakExists F.int F.cut
  let s := sin (2*π*d)
  have ps : 0 < s := (sharp hd hu).2.1
  let a := ε*s^2 / (6*π*(1+s*ε))
  have hp : 0 < a := by unfold a; positivity
  have narrow : 6*π*a < s := by
    unfold a
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith [mul_pos pi_pos ps]
  have hl : a ≤ d := by
    have hh : s ≤ 2*π*d := sin_le (by positivity)
    nlinarith [pi_pos]
  have hr : d+a ≤ 1/2 := by
    have hh : s ≤ π-2*π*d := by
      unfold s
      rw [← sin_pi_sub (2*π*d)]
      exact sin_le (by nlinarith [pi_pos])
    nlinarith [pi_pos]
  have eq : allowance d ε = a*s*ε/2 := by
    change ε^2*s^3/(12*π*(1+s*ε)) = a*s*ε/2
    unfold a
    field_simp
    ring
  have eq' : 3*π*(1/s+ε)*a^2 = a*s*ε/2 := by
    unfold a
    field_simp
    ring
  have lt : m < a*s/2 := by
    apply lt_of_mul_lt_mul_right _ he.le
    linarith only [fine,eq]
  have gap : 0 < a*s - 3*π*a^2 - m := by
    linarith only [lt,mul_lt_mul_of_pos_right narrow hp]
  have c := cost _ (norm_nonneg _) bd
  have g := gridControl F hd hu (norm_nonneg _) bd hp hl hr u
  have n := norm_add_le (spectrumError f d u) ((𝓕 (window d) u)/↑(sin (2*π*d)))
  rw [spectrumError,sub_add_cancel] at n
  have v : ‖𝓕 f u‖ ≤ ‖spectrumError f d u‖ + 1/s :=
    n.trans (add_le_add le_rfl (referenceBound hd hu u))
  have peak : ‖𝓕 f u‖ ≤ 1/s+ε := by
    apply le_of_mul_le_mul_left _ gap
    change a*s*‖spectrumError f d u‖ ≤ outerMass d f - (1-2*d) + 3*π*‖𝓕 f u‖*a^2 at g
    change Q + m*(1/s+ε) ≤ _ at cap
    linarith only [g,c,cap,eq,eq',mul_le_mul_of_nonneg_left v (mul_pos hp ps).le]
  exact c.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left peak hm))

/-- A fully rational sampling condition. No independent slope estimate is assumed. -/
theorem slopeFreeUpper {f : ℝ → ℂ} (F : UnitBand f) {d R h δ A ε : ℝ}
    (hd : 0 < d) (hu : d < 1/2) (hR : d < R) (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ A)
    (n : ℕ) (span : (n:ℝ)*h = R-d)
    (tail : ∀ x : ℝ, R < |x| → (f x).re ≤ A/x^2)
    (left right : ℕ → ℝ)
    (ml : ∀ i : ℕ, i < n → |(f (-R+(i:ℝ)*h+h/2)).re-left i| ≤ δ)
    (mr : ∀ i : ℕ, i < n → |(f (d+(i:ℝ)*h+h/2)).re-right i| ≤ δ)
    (he : 0 < ε)
    (fine : 3.141593*n*h^2*ε < safeBudget d ε)
    (ok : readingCap n h δ 0 R A left right + 3.141593*n*h^2*(1/safeSine d+ε)
      ≤ 1-2*d + safeBudget d ε) :
    outerMass d f ≤ readingCap n h δ 0 R A left right + 3.141593*n*h^2*(1/safeSine d+ε) := by
  let m : ℝ := 3.141593*n*h^2
  let Q := readingCap n h δ 0 R A left right
  have hm : 0 ≤ m := by unfold m; positivity
  have cost (B : ℝ) (hB : 0 ≤ B) (bd : ∀ t, ‖𝓕 f t‖ ≤ B) :
      outerMass d f ≤ Q + m*B := by
    have lip (x y : ℝ) : |(f x).re - (f y).re| ≤ 2*π*B*|x-y| := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans ((bandControl F.cont F.int F.cut hB bd).2 x y)
    apply (sampledUpper F hd hR hh hδ ha n span lip tail left right ml mr).trans
    unfold Q m readingCap
    linarith only [mul_le_mul_of_nonneg_right pi_lt_d6.le (show 0 ≤ (n:ℝ)*h^2*B by positivity)]
  obtain ⟨p,b⟩ := safeSine_bounds hd hu
  have g : Q + m*(1/sin (2*π*d)+ε) ≤ Q + m*(1/safeSine d+ε) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (one_div_le_one_div_of_le p b) le_rfl) hm)
  have j := safeBudget_le hd hu he
  exact (absorbPeak F hd hu he hm cost (fine.trans_le j)
    (g.trans (ok.trans (add_le_add le_rfl j)))).trans g

#print axioms absorbPeak
#print axioms slopeFreeUpper
end
end ConjectureLab.Brocard.Spill
