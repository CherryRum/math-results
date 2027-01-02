import ConjectureLab.Brocard.SpillSharp
import ConjectureLab.Brocard.Bandwidth
namespace ConjectureLab.Brocard.Spill
open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform
noncomputable section
set_option maxHeartbeats 1000000

theorem glbBeyond {d : ℝ} (hd : 1/2 ≤ d) : IsGLB (ratios d) 0 := by
  constructor
  · rintro r ⟨f,_,_,_,_,_,hp,rfl⟩
    exact div_nonneg (integral_nonneg fun x => le_max_right _ _) hp.le
  intro b h
  by_contra! hb
  let u := (1:ℝ)/2-min (b/4) (1/4)
  have hl : 0 < u := by unfold u; linarith [min_le_right (b/4) (1/4)]
  have hu : u < 1/2 := sub_lt_self _ (by positivity)
  have hi : 1-2*u < b := by unfold u; linarith [min_le_left (b/4) (1/4)]
  obtain ⟨f,c,i,r,o,z,m,e⟩ := (optimum hl hu).1
  have j : Integrable (fun x => max (f x).re 0) := i.re.pos_part
  apply hi.not_ge
  rw [← e]
  apply le_trans (h ⟨f,c,i,r,o,z,m,rfl⟩)
  apply div_le_div_of_nonneg_right _ m.le
  exact setIntegral_mono_set j.integrableOn (.of_forall fun _ => le_max_right _ _)
    (.of_forall fun x hx => (hu.trans_le hd).trans hx)

theorem critical : IsGLB (ratios (1/2)) 0 ∧ 0 ∉ ratios (1/2) := by
  refine ⟨glbBeyond le_rfl,?_⟩
  rintro ⟨f,c,i,_,⟨b,hb,hf⟩,z,m,e⟩
  let g := fun x => max (f x).re 0
  let S := {x : ℝ | 1/2 < |x|}
  have h : (∫ x in S, g x) = 0 := (div_eq_zero_iff.mp e).resolve_right m.ne'
  have hg : Integrable g := i.re.pos_part
  have cg : Continuous g := by unfold g; fun_prop
  have ae := (integral_eq_zero_iff_of_nonneg (f := g) (μ := volume.restrict S)
    (fun _ => le_max_right _ _) hg.integrableOn).mp h
  have os : IsOpen S := isOpen_lt continuous_const continuous_id.abs
  have he := (Measure.eqOn_open_of_ae_eq ae os cg.continuousOn
    continuous_zero.continuousOn).closure cg continuous_zero
  apply m.not_ge (Bandwidth.obstruction c hb hf _ z)
  intro x hx
  have fS : S = Iio (-(1/2:ℝ)) ∪ Ioi (1/2) := by
    ext t
    simp only [S,mem_ofPred_eq,mem_union,mem_Iio,mem_Ioi,lt_abs]
    rw [or_comm]
    exact or_congr (by constructor <;> intro h <;> linarith) Iff.rfl
  have mem : x ∈ closure S := by
    rw [fS,closure_union,closure_Iio,closure_Ioi]
    simp only [mem_union,mem_Iic,mem_Ici]
    rcases le_abs.mp hx with h|h <;> first | exact Or.inr h | exact Or.inl (by linarith)
  exact (le_max_left _ _).trans (le_of_eq (he mem))

#print axioms critical
end
end ConjectureLab.Brocard.Spill
