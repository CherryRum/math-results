import Rate
open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform Topology
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1200000

lemma sinLine {δ x : ℝ} (hs : δ ≤ 1/12) (hx : 0 ≤ x) (hu : x ≤ 8*δ) :
    (1-δ)*x ≤ sin x := by
  have hh : x^2 ≤ 6*δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 8*δ+x by linarith),
      mul_nonneg (show 0 ≤ δ by linarith) (sub_nonneg.mpr hs)]
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hh hx]) (sin_ge_sub_cube hx)

/-- The inner part of the two lobes at the half-integers. -/
lemma lobe {δ d x : ℝ} (hs : δ ≤ 1/12) (hd : d = 1/2-δ)
    (hl : d < |x|) (hr : |x| < 1/2) :
    π*(1-4*δ)*(1-d-|x|) ≤ (window d x).re := by
  have dp : 0 < d := by linarith
  let y := |x|
  change d < y at hl
  change y < _ at hr
  have u : 0 < 1-d-y := by linarith
  have v : 0 < y-d := by linarith
  have p : 0 ≤ 1-δ := by linarith
  have c : cos (2*π*d)-cos (2*π*x) =
      2*sin (π*(1-d-y))*sin (π*(y-d)) := by
    rw [show cos (2*π*x) = cos (2*π*y) by
          unfold y
          rw [← abs_of_pos (show 0 < 2*π by positivity), ← abs_mul, cos_abs,
              abs_of_pos (show 0 < 2*π by positivity)],
        cos_sub_cos,show (2*π*d+2*π*y)/2=π-π*(1-d-y) by ring,
        show (2*π*d-2*π*y)/2=-(π*(y-d)) by ring,sin_pi_sub,sin_neg]
    ring
  have hu := sinLine hs (show 0 ≤ π*(1-d-y) by positivity)
    (by nlinarith [pi_lt_four, mul_lt_mul_of_pos_right pi_lt_four u])
  have hv := sinLine hs (show 0 ≤ π*(y-d) by positivity)
    (by nlinarith [pi_lt_four, mul_lt_mul_of_pos_right pi_lt_four v])
  have b := mul_le_mul hu hv (by positivity) (le_trans (by positivity) hu)
  have k : (1-4*δ)*(y+d) ≤ 2*d*(1-δ)^2 := by
    calc
      _ ≤ (1-4*δ)*1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := by rw [hd]; nlinarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ 5-2*δ by linarith)]
  have z := mul_le_mul_of_nonneg_right k (show 0 ≤ π^2*(y-d)*(1-d-y) by positivity)
  rw [exterior dp hl,Complex.ofReal_re,c,← sq_abs x,div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0 < π*(y^2-d^2) by
    rw [sq_sub_sq]
    exact mul_pos pi_pos (mul_pos (by linarith) v))).mpr
  change π*(1-4*δ)*(1-d-y)*(π*(y^2-d^2)) ≤ _
  linear_combination z + 2*d*b


lemma subtractLobes {δ d : ℝ} (hp : 0 < δ) (hs : δ ≤ 1/12) (hd : d = 1/2-δ) :
    outerMass (1/2) (window d) + 3*π*(1-4*δ)*δ^2 ≤ (1-2*d)*sin (2*π*d) := by
  have dp : 0 < d := by linarith
  have du : d < 1/2 := by linarith
  let f := fun x : ℝ => max (window d x).re 0
  let c := π*(1-4*δ)
  have ig : Integrable f := (window_int dp du).re.pos_part
  let s := Ioo d (1/2)
  let t := Ioo (-(1/2)) (-d)
  let e := {x : ℝ | 1/2 < |x|}
  have dt : Disjoint s t := Set.disjoint_left.mpr fun _ h k => by linarith [h.1,k.2]
  have de : Disjoint e (s ∪ t) := by
    apply Set.disjoint_left.mpr
    intro x hx h
    change 1/2 < |x| at hx
    rcases lt_abs.mp hx with h'|h' <;> rcases h with h|h <;> linarith [h.1,h.2]
  have sub : e ∪ (s ∪ t) ⊆ {x : ℝ | d < |x|} := by
    rintro x (h|h|h)
    · exact du.trans h
    · exact lt_abs.mpr (.inl h.1)
    · exact lt_abs.mpr (.inr (show d < -x by linarith [h.2]))
  have a : 3*c*δ^2/2 ≤ ∫ x in s, f x := by
    have ci : Continuous (fun x : ℝ => c*(1-d-x)) := by fun_prop
    refine le_trans ?_ (setIntegral_mono_on (ci.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ig.integrableOn measurableSet_Ioo ?_)
    · unfold s
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le du.le,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
          intervalIntegrable_const ((show Continuous (fun x : ℝ => x) by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_const,smul_eq_mul,integral_id,hd]
      exact le_of_eq (by ring)
    · intro x hx
      have w := lobe hs hd (x := x)
      rw [abs_of_pos (dp.trans hx.1)] at w
      exact (w hx.1 hx.2).trans (le_max_left _ _)
  have b : 3*c*δ^2/2 ≤ ∫ x in t, f x := by
    unfold t
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (neg_le_neg du.le),
      ← intervalIntegral.integral_comp_neg,intervalIntegral.integral_of_le du.le,integral_Ioc_eq_integral_Ioo]
    refine a.trans (setIntegral_congr_fun measurableSet_Ioo ?_).le
    intro x hx
    simp only [f]
    rw [exterior dp (show d < |x| from lt_abs.mpr (.inl hx.1)),
        exterior dp (show d < |-x| by rw [abs_neg]; exact lt_abs.mpr (.inl hx.1)),
        neg_sq, mul_neg, cos_neg]
  have r := setIntegral_mono_set ig.integrableOn (.of_forall fun x => le_max_right _ _)
      (.of_forall fun _ h => sub h)
  rw [setIntegral_union de (measurableSet_Ioo.union measurableSet_Ioo) ig.integrableOn ig.integrableOn,
    setIntegral_union dt measurableSet_Ioo ig.integrableOn ig.integrableOn] at r
  rw [← (sharp dp du).2.2.2]
  refine le_trans ?_ r
  exact add_le_add le_rfl (by convert add_le_add a b using 1; unfold c; ring)

/-- The linear term in the cost is sharp, with a uniform additive error bound. -/
theorem sharpWitness {η : ℝ} (hp : 0 < η) (hu : η ≤ 1/4) :
    ∃ f : ℝ → ℂ, Continuous f ∧ Integrable f ∧ (∀ x, (f x).im = 0) ∧
      (f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ)))) ∧
      (∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0) ∧ 0 < (𝓕 f 0).re ∧
      outerMass (1/2) f / (𝓕 f 0).re ≤ η ∧
      halfMode f / (𝓕 f 0).re ≤ 1/(4*π*η) + 7/π := by
  let δ := 2*η/(1+24*η)
  have p : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1/12 := by
    unfold δ
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [hu]
  let d := 1/2-δ
  have hd : 0 < d := by unfold d;linarith
  have du : d < 1/2 := by unfold d;linarith
  obtain ⟨mw,sw,zw,_⟩ := sharp hd du
  have mp : 0 < (𝓕 (window d) 0).re := mw.symm ▸ sw
  have ms : (𝓕 (window d) 0).re = sin (2*π*δ) := by
    rw [mw,show 2*π*d=π-2*π*δ by unfold d;ring,sin_pi_sub]
  refine ⟨window d,cont _,window_int hd du,?_,decay hd du,zw,mp,?_,?_⟩
  · intro x
    rw [window_real, Complex.ofReal_im]
  · apply (div_le_iff₀ mp).mpr
    have sub := subtractLobes p hs (show d = 1/2-δ from rfl)
    rw [← mw,show 1-2*d=2*δ by unfold d; ring] at sub
    have ml : (𝓕 (window d) 0).re ≤ 2*π*δ := by rw [ms]; exact sin_le (by positivity)
    have k := mul_le_mul_of_nonneg_left ml
      (show 0 ≤ 3*δ/2*(1-4*δ) from mul_nonneg (by positivity) (by linarith))
    have b : δ/2+6*δ^2 ≤ η := by
      have t : δ*(1+24*η)=2*η := by unfold δ;field_simp
      have u : δ ≤ 2*η := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left u p.le]
    linear_combination sub + k + (𝓕 (window d) 0).re*b
  · have al : halfMode (window d) ≤ 1 := by
      have m (t : ℝ) : (𝓕 (window d) t).re ≤ 1 := by
        rw [transform hd du]
        exact sin_le_one _
      unfold halfMode
      linarith [m (1/2),m (-1/2)]
    have ml : (1-δ)*(2*π*δ) ≤ (𝓕 (window d) 0).re := by
      rw [ms]
      exact sinLine hs (by positivity) (by nlinarith [pi_lt_four])
    have ce : 1/(4*π*η)+7/π = (1+2*δ)/(2*π*δ) := by
      unfold δ
      field_simp
      ring
    rw [ce]
    apply (div_le_div_iff₀ mp (by positivity)).mpr
    calc
      _ ≤ 1 * (2*π*δ) := mul_le_mul_of_nonneg_right al (by positivity)
      _ ≤ (1+2*δ)*((1-δ)*(2*π*δ)) := by
        rw [← mul_assoc (1+2*δ)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left ml (by positivity)


def modeCosts (η : ℝ) : Set ℝ :=
  {z | ∃ (f : ℝ → ℂ) (b : ℝ), Continuous f ∧ Integrable f ∧
    (∀ x, (f x).im = 0) ∧ 1 < b ∧ (f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b))) ∧
    (∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0) ∧ 0 < (𝓕 f 0).re ∧
    outerMass (1/2) f / (𝓕 f 0).re ≤ η ∧ z = halfMode f / (𝓕 f 0).re}

theorem costBounds {η : ℝ} (hp : 0 < η) (hu : η ≤ 1/4) :
    1/(4*π*η) ≤ sInf (modeCosts η) ∧ sInf (modeCosts η) ≤ 1/(4*π*η)+7/π := by
  obtain ⟨f,hc,hi,hr,hf,hz,hm,he,ha⟩ := sharpWitness hp hu
  have w : halfMode f / (𝓕 f 0).re ∈ modeCosts η :=
    ⟨f,2,hc,hi,hr,by norm_num,hf,hz,hm,he,rfl⟩
  have lo : ∀ z ∈ modeCosts η, 1/(4*π*η) ≤ z := by
    rintro z ⟨g,b,gc,gi,gr,gb,gf,gz,gm,ge,rfl⟩
    exact necessaryRate gc gi gr gb gf gz gm hp hu ge
  exact ⟨le_csInf ⟨_,w⟩ lo, (csInf_le ⟨_,lo⟩ w).trans ha⟩

theorem sharpLimit :
    Tendsto (fun η : ℝ => η * sInf (modeCosts η)) (𝓝[>] (0:ℝ)) (𝓝 (1/(4*π))) := by
  have b : ∀ᶠ η in 𝓝[>] (0:ℝ), 1/(4*π) ≤ η * sInf (modeCosts η) ∧
      η * sInf (modeCosts η) ≤ 1/(4*π)+η*(7/π) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with η hp hu
    change 0 < η at hp
    obtain ⟨l,u⟩ := costBounds hp (le_of_lt hu)
    have e : η*(1/(4*π*η))=1/(4*π) := by field_simp
    constructor
    · exact e.ge.trans (mul_le_mul_of_nonneg_left l hp.le)
    · refine (mul_le_mul_of_nonneg_left u hp.le).trans ?_
      rw [mul_add,e]
  have high : Tendsto (fun η : ℝ => 1/(4*π)+η*(7/π)) (𝓝[>] (0:ℝ)) (𝓝 (1/(4*π))) := by
    have c : Continuous (fun η : ℝ => 1/(4*π)+η*(7/π)) := by fun_prop
    simpa using c.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
    (b.mono fun _ h => h.1) (b.mono fun _ h => h.2)

#print axioms sharpWitness
#print axioms costBounds
#print axioms sharpLimit
end
end ConjectureLab.Brocard.Spill
