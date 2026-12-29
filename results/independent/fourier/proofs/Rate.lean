import Quantitative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform Topology
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1200000

/-- The optimal growth order of the spectral cost, with explicit absolute constants. -/
theorem witnessRate {η : ℝ} (hp : 0 < η) (hu : η ≤ 1/4) :
    ∃ f : ℝ → ℂ, Continuous f ∧ Integrable f ∧ (∀ x, (f x).im = 0) ∧
      (f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ)))) ∧
      (∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0) ∧ 0 < (𝓕 f 0).re ∧
      outerMass (1/2) f / (𝓕 f 0).re ≤ η ∧
      halfMode f / (𝓕 f 0).re ≤ 1/(2*η) := by
  let d := (1-η)/2
  have hd : 0 < d := by unfold d;linarith
  have du : d < 1/2 := by unfold d;linarith
  obtain ⟨mw,sw,zw,ew⟩ := sharp hd du
  have mp : 0 < (𝓕 (window d) 0).re := mw.symm ▸ sw
  refine ⟨window d,cont _,window_int hd du,?_,decay hd du,zw,mp,?_,?_⟩
  · intro x
    rw [window_real, Complex.ofReal_im]
  · apply (div_le_iff₀ mp).mpr
    have ig : Integrable (fun x => max (window d x).re 0) := (window_int hd du).re.pos_part
    have sub : {x : ℝ | 1/2 < |x|} ⊆ {x : ℝ | d < |x|} := fun _ h => du.trans h
    unfold outerMass
    refine (setIntegral_mono_set ig.integrableOn (.of_forall fun _ => le_max_right _ _)
      (.of_forall fun _ h => sub h)).trans ?_
    rw [ew,mw,show 1-2*d=η by unfold d;ring]
  · have al : halfMode (window d) ≤ 1 := by
      have m (t : ℝ) : (𝓕 (window d) t).re ≤ 1 := by
        rw [transform hd du]
        exact sin_le_one _
      unfold halfMode
      linarith [m (1/2),m (-1/2)]
    have ml : 2*η ≤ (𝓕 (window d) 0).re := by
      rw [mw,show 2*π*d = π - π*η by unfold d;ring,sin_pi_sub]
      have h := mul_le_sin (show 0 ≤ π*η by positivity) (by nlinarith [pi_pos])
      rwa [show 2/π * (π*η) = 2*η by field_simp] at h
    apply (div_le_div_iff₀ mp (by positivity)).mpr
    rw [one_mul]
    exact (mul_le_of_le_one_left (by positivity) al).trans ml

theorem necessaryRate {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hr : ∀ x, (f x).im = 0)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hz : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0) (hm : 0 < (𝓕 f 0).re)
    {η : ℝ} (hp : 0 < η) (hu : η ≤ 1/4)
    (cost : outerMass (1/2) f / (𝓕 f 0).re ≤ η) :
    1/(4*π*η) ≤ halfMode f / (𝓕 f 0).re := by
  have c := (div_le_iff₀ hm).mp cost
  have e := criticalProduct hc hi hr hb hf hz hm (c.trans (by nlinarith))
  have ep : 0 ≤ outerMass (1/2) f := integral_nonneg fun x => le_max_right _ _
  have p : 0 ≤ 4 * π * halfMode f := by
    by_contra! l
    exact (sq_pos_of_pos hm).not_ge (e.trans (mul_nonpos_of_nonpos_of_nonneg l.le ep))
  have v := e.trans (mul_le_mul_of_nonneg_left c p)
  apply (div_le_div_iff₀ (by positivity) hm).mpr
  apply le_of_mul_le_mul_right _ hm
  convert v using 1 <;> ring

#print axioms witnessRate
#print axioms necessaryRate
end
end ConjectureLab.Brocard.Spill
