import Parameter

open Real Set MeasureTheory
namespace ConjectureLab.Brocard.Spill

/-- The two open half intervals around a, with the central point omitted. -/
def cell (a h : ℝ) := Ioo (a-h) a ∪ Ioo a (a+h)

private lemma cellBounds {a h x : ℝ} (hx : x ∈ cell a h) :
    a - h < x ∧ x < a + h := by
  rcases hx with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> constructor <;> linarith

lemma cellSub {a h : ℝ} (hu : |a|+h ≤ 1/2) :
    cell a h ⊆ Ioc (-(1/2:ℝ)) (1/2) := by
  intro x hx
  obtain ⟨hl, hr⟩ := cellBounds hx
  constructor
  · linarith [neg_le_abs a]
  · linarith [le_abs_self a]

private lemma affineOnOpen {w : ℝ → ℝ} {u v c m : ℝ}
    (huv : u ≤ v) (hw : IntegrableOn w (Ioo u v))
    (h : ∀ x ∈ Ioo u v, c + m*x ≤ w x) :
    (v-u)*c + m*((v^2-u^2)/2) ≤ ∫ x in Ioo u v, w x := by
  have hf : Continuous (fun x : ℝ => c + m*x) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hi : IntervalIntegrable (fun x : ℝ => m*x) volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hle := setIntegral_mono_on (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    hw measurableSet_Ioo h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul, integral_id] at hle
  exact hle

/-- Adding the two half-interval estimates cancels the free scalar p. -/
lemma pairError {w : ℝ → ℝ} {a h R p L : ℝ} (hh : 0 < h)
    (hw : IntegrableOn w (cell a h))
    (hl : ∀ x ∈ Ioo (a-h) a, R ≤ 4*w x + p + L*|x-a|)
    (hr : ∀ x ∈ Ioo a (a+h), R ≤ 4*w x - p + L*|x-a|) :
    2*h*R ≤ 4*(∫ x in cell a h, w x) + L*h^2 := by
  have hi : IntegrableOn w (Ioo (a-h) a) := hw.mono_set subset_union_left
  have hj : IntegrableOn w (Ioo a (a+h)) := hw.mono_set subset_union_right
  have h₁ := affineOnOpen (c := (R-p-L*a)/4) (m := L/4) (sub_le_self a hh.le) hi (by
    intro x hx
    have q := hl x hx
    rw [abs_of_neg (sub_neg.mpr hx.2)] at q
    linarith only [q])
  have h₂ := affineOnOpen (c := (R+p+L*a)/4) (m := -L/4) (le_add_of_nonneg_right hh.le) hj (by
    intro x hx
    have q := hr x hx
    rw [abs_of_pos (sub_pos.mpr hx.1)] at q
    linarith only [q])
  have hd : Disjoint (Ioo (a-h) a) (Ioo a (a+h)) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1.le
  rw [cell, setIntegral_union hd measurableSet_Ioo hi hj]
  linarith only [h₁, h₂]

/-- Both error cells fit inside one period without overlap, including at h = d. -/
lemma cellsError {w : ℝ → ℝ} {d h : ℝ} (hh : 0 < h) (hl : h ≤ d)
    (hu : d+h ≤ 1/2) (hw : IntegrableOn w (Ioc (-(1/2:ℝ)) (1/2)))
    (hn : ∀ x, 0 ≤ w x) :
    (∫ x in cell d h, w x) + (∫ x in cell (-d) h, w x) ≤
      ∫ x in Ioc (-(1/2:ℝ)) (1/2), w x := by
  have hd := hh.le.trans hl
  have hp := cellSub (a := d) (h := h) (by rwa [abs_of_nonneg hd])
  have hm := cellSub (a := -d) (h := h) (by rwa [abs_neg, abs_of_nonneg hd])
  have hs : Disjoint (cell d h) (cell (-d) h) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    linarith only [hl, (cellBounds hx).1, (cellBounds hy).2]
  have hmeas : MeasurableSet (cell (-d) h) := measurableSet_Ioo.union measurableSet_Ioo
  rw [← setIntegral_union hs hmeas (hw.mono_set hp) (hw.mono_set hm)]
  exact setIntegral_mono_set hw (.of_forall hn) (.of_forall (fun _ hx => union_subset hp hm hx))

#print axioms cellSub
#print axioms pairError
#print axioms cellsError
end ConjectureLab.Brocard.Spill
