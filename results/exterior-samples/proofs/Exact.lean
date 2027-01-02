import SharpRate

/-! Sharp critical trade-off.  The profile below has signed mass two.
    Work with the very same admissible set as in SharpRate. -/
open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform Topology
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1400000

def baseWave (x : ℝ) := window (1/4) ((1/2)*x)
def wave (a : ℝ) := baseWave - (-(2*a)) • window (1/2)

lemma baseInt : Integrable baseWave :=
  (window_int (by norm_num : (0:ℝ) < 1/4) (by norm_num)).comp_mul_left' (by norm_num)

lemma waveData (a : ℝ) :
    Continuous (wave a) ∧ Integrable (wave a) ∧ (∀ x, (wave a x).im = 0) ∧
    (wave a =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ)))) ∧
    (∀ t : ℝ, 1 ≤ |t| → 𝓕 (wave a) t = 0) ∧
    (𝓕 (wave a) 0).re = 2 ∧ halfMode (wave a) = 2*a := by
  have p : (0:ℝ) < 1/4 := by norm_num
  have q : (1:ℝ)/4 < 1/2 := by norm_num
  have r : (0:ℝ) < 1/2 := by norm_num
  have s : (1:ℝ)/2 < 3/4 := by norm_num
  have ct : Continuous baseWave := (cont _).comp (continuous_const.mul continuous_id)
  have de : baseWave =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    apply ((decay p q).comp_tendsto (tendsto_cocompact_mul_left₀ r.ne')).trans
    apply IsBigO.of_bound ((1/2:ℝ)^(-(2:ℝ)))
    filter_upwards with y
    simp only [Function.comp_apply,abs_mul,abs_of_pos r,mul_rpow r.le (abs_nonneg y),
      norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ)^(-(2:ℝ))),le_refl]
  have tr (t : ℝ) : 𝓕 baseWave t = (2:ℝ) • arc (1/4) (2*t) := by
    have j := halfFourier baseWave (2*t)
    rw [show (fun y : ℝ => baseWave (2*y)) = window (1/4) by
          funext y; unfold baseWave; rw [show 1/2*(2*y) = y by ring],
        transform p q,show 2*t/2 = t by ring] at j
    rw [j,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have i := window_intWide r s
  have ft (t : ℝ) : 𝓕 (wave a) t = (2:ℝ) • arc (1/4) (2*t) -
      (-(2*a)) • arc (1/2) t := by
    unfold wave
    rw [lincomb baseInt i,tr,transformWide r s]
  refine ⟨ct.sub ((cont _).const_smul _),baseInt.sub (i.smul _),?_,
    de.sub ((decayWide r s).const_smul_left _),?_,?_,?_⟩
  · intro x
    simp [wave,baseWave,window_real]
  · intro t ht
    have h : 1 ≤ |2*t| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    rw [ft,arc_zero _ _ h,arc_zero _ _ ht,smul_zero,smul_zero,sub_zero]
  · rw [ft,mul_zero]
    simp only [arc,abs_zero,sub_zero,max_eq_right zero_le_one,mul_one,Complex.sub_re,
      Complex.ofReal_re,Complex.smul_re,smul_eq_mul,show 2*π*(1/2)=π by ring,
      show 2*π*(1/4)=π/2 by ring,sin_pi,sin_pi_div_two,mul_zero,sub_zero]
  · have t : arc (1/2) (1/2) = 1 := by
      unfold arc
      rw [abs_of_pos r,max_eq_right (by norm_num : (0:ℝ) ≤ 1 - 1/2),
        show 2*π*(1/2)*(1-1/2) = π/2 by ring,sin_pi_div_two,Complex.ofReal_one]
    have t' : arc (1/2) (-1/2) = 1 := by
      rw [show (-1:ℝ)/2 = -(1/2) by ring]
      simpa only [arc,abs_neg] using t
    unfold halfMode
    rw [ft,ft,arc_zero (1/4) (2*(1/2)) (by norm_num),
      arc_zero (1/4) (2*(-1/2)) (by norm_num),t,t']
    simp only [smul_zero,Complex.sub_re,Complex.zero_re,Complex.smul_re,Complex.one_re,
      smul_eq_mul]
    ring

lemma waveExterior (a x : ℝ) (hx : 1/4 < |x|) :
    (wave a (2*x)).re = (1/4 / (π * (x^2-(1/4:ℝ)^2))) *
      (-cos (2*π*x)) * (1 + 2*a*cos (2*π*x)) := by
  have hx' : 1/2 < |2*x| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  simp only [wave,Pi.sub_apply,Pi.smul_apply,Complex.sub_re,Complex.smul_re,smul_eq_mul,
    baseWave,show 1/2*(2*x) = x by ring,exterior (by norm_num) hx,exterior (by norm_num) hx',
    Complex.ofReal_re,show 2*π*(1/4) = π/2 by ring,cos_pi_div_two,
    show 2*π*(1/2) = π by ring,cos_pi,show 2*π*(2*x) = 2*(2*π*x) by ring,
    cos_two_mul,show (2*x)^2-(1/2:ℝ)^2 = 4*(x^2-(1/4:ℝ)^2) by ring]
  have hp : 0 < x^2-(1/4:ℝ)^2 := by rw [← sq_abs x]; nlinarith
  field_simp
  ring

/-- The active strips are exactly those on which the lower bound charges mass. -/
lemma activeStrips {a h : ℝ} (ha : 0 ≤ a) (hl : 0 < h) (hu : h ≤ 1/2)
    (le : 2*a*sin (π*h) ≤ 1) (edge : h = 1/2 ∨ 2*a*sin (π*h) = 1)
    {x : ℝ} (hx : 1/4 < |x|) :
    max (wave a (2*x)).re 0 =
      (stripes (1/4) \ stripes (1/4+h/2)).indicator (fun t => (wave a (2*t)).re) x := by
  have mem : x ∈ stripes (1/4) \ stripes (1/4+h/2) ↔
      cos (2*π*x) < 0 ∧ -sin (π*h) ≤ cos (2*π*x) := by
    rw [Set.mem_sdiff,stripes_iff (by norm_num) (by norm_num),
      stripes_iff (by linarith) (by linarith),
      show 2*π*(1/4) = π/2 by ring,cos_pi_div_two,
      show 2*π*(1/4+h/2) = π*h+π/2 by ring,cos_add_pi_div_two,not_lt]
  have p : 0 < x^2-(1/4:ℝ)^2 := by rw [← sq_abs x]; nlinarith
  have c : 0 < 1/4 / (π * (x^2-(1/4:ℝ)^2)) := by positivity
  have ap : 0 ≤ 2*a := by positivity
  by_cases b : cos (2*π*x) < 0 ∧ -sin (π*h) ≤ cos (2*π*x)
  · rw [indicator_of_mem (mem.mpr b)]
    apply max_eq_left
    rw [waveExterior _ _ hx]
    exact mul_nonneg (mul_nonneg c.le (neg_nonneg.mpr b.1.le))
      (by linarith [mul_le_mul_of_nonneg_left b.2 ap])
  rw [indicator_of_notMem (mt mem.mp b)]
  apply max_eq_right
  rw [waveExterior _ _ hx]
  by_cases t : cos (2*π*x) < 0
  · have v : cos (2*π*x) < -sin (π*h) := lt_of_not_ge (fun z => b ⟨t,z⟩)
    rcases edge with rfl | e
    · rw [show π*(1/2) = π/2 by ring,sin_pi_div_two] at v
      exact ((neg_one_le_cos _).not_gt v).elim
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg c.le (neg_nonneg.mpr t.le))
      (by linarith [mul_le_mul_of_nonneg_left v.le ap])
  · have cp := le_of_not_gt t
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos c.le
      (neg_nonpos.mpr cp)) (by linarith [mul_nonneg ap cp])

theorem waveMass {a h : ℝ} (ha : 0 ≤ a) (hl : 0 < h) (hu : h ≤ 1/2)
    (le : 2*a*sin (π*h) ≤ 1) (edge : h = 1/2 ∨ 2*a*sin (π*h) = 1) :
    outerMass (1/2) (wave a) / 2 = h - 2*a*(1-cos (π*h))/π := by
  obtain ⟨hc,hi,hr,hf,hz,hm,he⟩ := waveData a
  let g := fun y : ℝ => wave a (2*y)
  have ig : Integrable g := hi.comp_mul_left' (by norm_num : (2:ℝ) ≠ 0)
  have cg : Continuous g := by unfold g; fun_prop
  have dg : g =O[cocompact ℝ] (fun y : ℝ => |y| ^ (-(2:ℝ))) := by
    apply (hf.comp_tendsto (tendsto_cocompact_mul_left₀ (by norm_num : (2:ℝ) ≠ 0))).trans
    apply IsBigO.of_bound ((2:ℝ)^(-(2:ℝ)))
    filter_upwards with y
    simp only [Function.comp_apply,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      mul_rpow (by norm_num : (0:ℝ)≤2) (abs_nonneg y),norm_mul,Real.norm_of_nonneg
        (by positivity : (0:ℝ) ≤ 2^(-(2:ℝ))),le_refl]
  have cut (n : ℤ) (hn : 2 ≤ |n|) : 𝓕 g (n:ℝ) = 0 := by
    have kn : (2:ℝ) ≤ |(n:ℝ)| := by rw [← Int.cast_abs];exact_mod_cast hn
    have w : 1 ≤ |(n:ℝ)/2| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
    unfold g
    rw [halfFourier,hz _ w,smul_zero]
  let d := 1/4+h/2
  have dl : 0 < d := by unfold d; linarith
  have du : d ≤ 1/2 := by unfold d; linarith
  have s : stripes d ⊆ stripes (1/4) := by
    intro x hx
    change d < Int.fract x ∧ Int.fract x < 1-d at hx
    change 1/4 < Int.fract x ∧ Int.fract x < 1-1/4
    unfold d at hx
    constructor <;> linarith
  have ms (y : ℝ) : MeasurableSet (stripes y) := measurable_fract measurableSet_Ioo
  let U := stripes (1/4) \ stripes d
  have j : (∫ x in U, (g x).re) = h*(𝓕 g 0).re -
      ((𝓕 g 1).re + (𝓕 g (-1)).re) * (1-cos (π*h)) / π := by
    unfold U
    rw [setIntegral_sdiff (f := fun x => (g x).re) (ms d) ig.re.integrableOn s,
      massBand cg ig (fun y => hr _) (by norm_num : (1:ℝ)<2) dg cut (by norm_num) (by norm_num),
      massBand cg ig (fun y => hr _) (by norm_num : (1:ℝ)<2) dg cut dl du,show 2*π*(1/4) = π/2 by ring,
      show 2*π*d = π*h + π/2 by unfold d; ring,sin_pi_div_two,sin_add_pi_div_two]
    unfold d
    ring
  have main : outerMass (1/4) g = ∫ x in U, (g x).re := by
    have msU : MeasurableSet U := (ms _).diff (ms _)
    have sub : U ⊆ {x : ℝ | 1/4 < |x|} := fun _ z => outside z.1
    unfold outerMass
    rw [← inter_eq_self_of_subset_right sub, ← setIntegral_indicator msU]
    exact setIntegral_congr_fun (isOpen_lt continuous_const continuous_id.abs).measurableSet
      (fun x hx => activeStrips ha hl hu le edge hx)
  rw [j] at main
  unfold g at main
  rw [halfOuter,halfFourier,halfFourier,halfFourier,zero_div] at main
  simp only [Complex.smul_re,smul_eq_mul,hm,show (-1:ℝ)/2 = -(1/2) by ring] at main
  unfold halfMode at he
  rw [show (-1:ℝ)/2 = -(1/2) by ring] at he
  rw [div_eq_inv_mul,main]
  linear_combination -((1-cos (π*h))/π) * he

/-- The former two-sided estimate can be replaced by an attained minimum. -/
theorem exactCost {a h : ℝ} (ha : 0 ≤ a) (hl : 0 < h) (hu : h ≤ 1/2)
    (le : 2*a*sin (π*h) ≤ 1) (edge : h = 1/2 ∨ 2*a*sin (π*h) = 1) :
    IsLeast (modeCosts (h - 2*a*(1-cos (π*h))/π)) a := by
  constructor
  · obtain ⟨hc,hi,hr,hf,hz,hm,he⟩ := waveData a
    refine ⟨wave a,2,hc,hi,hr,by norm_num,hf,hz,by rw [hm]; norm_num,?_,?_⟩
    · rw [hm,waveMass ha hl hu le edge]
    · rw [he,hm]; ring
  rintro z ⟨f,b,hc,hi,hr,hb,hf,hz,hm,hlow,rfl⟩
  have bnd := criticalBound hc hi hr hb hf hz hl.le hu
  have h1 : 0 < π*h := mul_pos pi_pos hl
  have h2 : π*h ≤ π := by nlinarith [pi_pos]
  have gap : 0 < 1 - cos (π*h) := by
    have lt := cos_lt_cos_of_nonneg_of_le_pi le_rfl h2 h1
    rw [cos_zero] at lt
    exact sub_pos.mpr lt
  have cmp := bnd.trans ((div_le_iff₀ hm).mp hlow)
  apply (le_div_iff₀ hm).mpr
  apply le_of_mul_le_mul_right _ (show 0 < 2*(1-cos (π*h))/π by positivity)
  linear_combination cmp

#print axioms exactCost

def budget (h : ℝ) := h - sin (π*h) / ((1+cos (π*h))*π)

lemma budgetMin {h : ℝ} (hl : 0 < h) (hu : h ≤ 1/2) :
    IsLeast (modeCosts (budget h)) (1/(2*sin (π*h))) := by
  have hp : 0 < π*h := mul_pos pi_pos hl
  have hq : π*h ≤ π/2 := by nlinarith [pi_pos]
  have hs : 0 < sin (π*h) := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
  have hc : 0 ≤ cos (π*h) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hq⟩
  have hc' : 0 < 1 + cos (π*h) := by positivity
  have j : 2*(1/(2*sin (π*h)))*sin (π*h) = 1 := by field_simp
  have b : budget h = h - 2*(1/(2*sin (π*h)))*(1-cos (π*h))/π := by
    unfold budget
    congr 1
    field_simp
    nlinarith [sin_sq_add_cos_sq (π*h)]
  rw [b]
  exact exactCost (by positivity) hl hu j.le (.inr j)

/-- The curved branch covers every positive budget up to the junction. -/
theorem exactSmall {η : ℝ} (hp : 0 < η) (hu : η ≤ 1/2-1/π) :
    ∃ h ∈ Ioc (0:ℝ) (1/2), budget h = η ∧
      IsLeast (modeCosts η) (1/(2*sin (π*h))) := by
  have contB : ContinuousOn budget (Icc 0 (1/2)) := by
    unfold budget
    have sn : Continuous (fun h : ℝ => sin (π*h)) := by fun_prop
    have cs : Continuous (fun h : ℝ => (1+cos (π*h))*π) := by fun_prop
    refine continuousOn_id.sub (sn.continuousOn.div cs.continuousOn ?_)
    intro x hx
    have q : 0 ≤ cos (π*x) := cos_nonneg_of_mem_Icc
      ⟨by nlinarith [pi_pos,hx.1],by nlinarith [pi_pos,hx.2]⟩
    exact (show 0 < (1+cos (π*x))*π by positivity).ne'
  have lo : budget 0 = 0 := by simp [budget]
  have hi : budget (1/2) = 1/2-1/π := by
    rw [budget,show π*(1/2) = π/2 by ring,sin_pi_div_two,cos_pi_div_two]; ring
  obtain ⟨h,hh,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) contB
    (show η ∈ Icc (budget 0) (budget (1/2)) by rw [lo,hi]; exact ⟨hp.le,hu⟩)
  have pos : 0 < h := hh.1.lt_of_ne (by rintro rfl; linarith)
  refine ⟨h,⟨pos,hh.2⟩,e,?_⟩
  rw [← e]
  exact budgetMin pos hh.2

/-- Linear branch including both endpoints. -/
theorem exactLinear {η : ℝ} (hl : 1/2-1/π ≤ η) (hu : η ≤ 1/2) :
    IsLeast (modeCosts η) (π*(1/2-η)/2) := by
  have pos : 0 ≤ π*(1/2-η)/2 := div_nonneg
    (mul_nonneg pi_pos.le (sub_nonneg.mpr hu)) (by norm_num)
  have bd : 2*(π*(1/2-η)/2)*sin (π*(1/2)) ≤ 1 := by
    rw [show π*(1/2) = π/2 by ring,sin_pi_div_two]
    have b := (le_div_iff₀ pi_pos).mp (show 1/2-η ≤ 1/π by linarith)
    linarith
  have q := exactCost pos (by norm_num : (0:ℝ) < 1/2) le_rfl bd (.inl rfl)
  rwa [show 1/2-2*(π*(1/2-η)/2)*(1-cos (π*(1/2)))/π = η by
    rw [show π*(1/2) = π/2 by ring,cos_pi_div_two]
    field_simp
    ring] at q

#print axioms exactSmall
#print axioms exactLinear
end
end ConjectureLab.Brocard.Spill
