import FoldError

open Real Set MeasureTheory

namespace ConjectureLab.Brocard.Spill
noncomputable section

private lemma outerPieces {f : ℝ → ℂ} (F : UnitBand f) {d : ℝ} (hd : 0 < d) :
    outerMass d f = (∫ x in Iic (-d), max (f x).re 0) +
      (∫ x in Ioi d, max (f x).re 0) := by
  have hi : Integrable (fun x => max (f x).re 0) := F.int.re.pos_part
  have eq : {x : ℝ | d < |x|} = Iio (-d) ∪ Ioi d := by
    ext x
    simp only [mem_ofPred, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have ds : Disjoint (Iio (-d)) (Ioi d) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (neg_le_self hd.le)) (lt_trans hy hx)
  rw [outerMass, eq, setIntegral_union ds measurableSet_Ioi hi.integrableOn hi.integrableOn,
    integral_Iic_eq_integral_Iio]

/-- Add bounds on the two finite intervals and on the remaining tails. -/
lemma outerCap {f : ℝ → ℂ} (F : UnitBand f) {d R U V T : ℝ} (hd : 0 < d) (hR : d < R)
    (neg : (∫ x in Ioc (-R) (-d), max (f x).re 0) ≤ U)
    (pos : (∫ x in Ioc d R, max (f x).re 0) ≤ V) (tail : outerMass R f ≤ T) :
    outerMass d f ≤ U+V+T := by
  have hi : Integrable (fun x => max (f x).re 0) := F.int.re.pos_part
  have left : Disjoint (Iic (-R)) (Ioc (-R) (-d)) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx) hy.1
  have right : Disjoint (Ioc d R) (Ioi R) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  rw [outerPieces F (hd.trans hR)] at tail
  rw [outerPieces F hd, ← Iic_union_Ioc_eq_Iic (neg_le_neg hR.le),
    ← Ioc_union_Ioi_eq_Ioi hR.le,
    setIntegral_union left measurableSet_Ioc hi.integrableOn hi.integrableOn,
    setIntegral_union right measurableSet_Ioi hi.integrableOn hi.integrableOn]
  linarith only [neg, pos, tail]

/-- A one-sided inverse-square envelope gives an explicit two-sided tail bound. -/
lemma tailCap {f : ℝ → ℂ} (F : UnitBand f) {R A : ℝ} (hR : 0 < R) (ha : 0 ≤ A)
    (bound : ∀ x : ℝ, R < |x| → (f x).re ≤ A/x^2) : outerMass R f ≤ 2*A/R := by
  let g := fun x : ℝ => max (f x).re 0
  have hi : Integrable g := F.int.re.pos_part
  have major (x : ℝ) (hx : R < |x|) : g x ≤ A/x^2 :=
    max_le (bound x hx) (div_nonneg ha (sq_nonneg _))
  have sideBound (k : ℝ → ℝ) (i : Integrable k) (h : ∀ x : ℝ, R < x → k x ≤ A/x^2) :
      (∫ x in Ioi R, k x) ≤ A/R := by
    have h2 : (-2 : ℝ) < -1 := by norm_num
    calc
      _ ≤ ∫ x in Ioi R, A * x ^ (-2 : ℝ) := by
        refine setIntegral_mono_on i.integrableOn
          ((integrableOn_Ioi_rpow_of_lt h2 hR).const_mul A) measurableSet_Ioi ?_
        intro x hx
        rw [Real.rpow_neg (hR.trans hx).le, Real.rpow_two, ← div_eq_mul_inv]
        exact h x hx
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt h2 hR,
          show (-2:ℝ) + 1 = -1 by norm_num, Real.rpow_neg hR.le, Real.rpow_one]
        simp [div_eq_mul_inv]
  rw [outerPieces F hR, ← integral_comp_neg_Ioi R (fun x => max (f x).re 0)]
  have h1 := sideBound (fun x => g (-x)) hi.comp_neg (by
    intro x hx
    simpa only [neg_sq] using major (-x) (by rw [abs_neg, abs_of_pos (hR.trans hx)]; exact hx))
  have h2 := sideBound g hi (fun x hx => major x (hx.trans_le (le_abs_self _)))
  exact (add_le_add h1 h2).trans (le_of_eq (by ring))

#print axioms outerCap
#print axioms tailCap

end
end ConjectureLab.Brocard.Spill
