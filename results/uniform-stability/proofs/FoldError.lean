import Parameter
open Real Set Filter Asymptotics MeasureTheory
open scoped FourierTransform Topology
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1200000

structure UnitBand (f : ℝ → ℂ) : Prop where
  cont : Continuous f
  int : Integrable f
  real : ∀ x, (f x).im = 0
  decay : ∃ b : ℝ, 1 < b ∧ f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b))
  cut : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0
  unit : 𝓕 f 0 = 1

def excess (d : ℝ) (f : ℝ → ℂ) := outerMass d f - (1-2*d)

def wrong (d : ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  {u : ℝ | d < |u|}.indicator (fun u => max (f u).re 0) x -
    (stripes d).indicator (fun u => (f u).re) x

def stacked (d : ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  ∑' n : ℤ, wrong d f (x+n)

variable {f : ℝ → ℂ} {d : ℝ}

lemma UnitBand.atInt (F : UnitBand f) (n : ℤ) (hn : n ≠ 0) : 𝓕 f n = 0 := by
  apply F.cut
  rw [← Int.cast_abs]
  exact_mod_cast (show 1 ≤ |n| by have := abs_pos.mpr hn; omega)

lemma UnitBand.samples (F : UnitBand f) (x : ℝ) :
    HasSum (fun n : ℤ => f (x+n)) 1 := by
  obtain ⟨_,hb,hf⟩ := F.decay
  have hn : Summable (fun n : ℤ => 𝓕 f n) :=
    summable_of_ne_finset_zero (s := {0}) (fun n h => F.atInt n (by simpa using h))
  have p := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable F.cont hb hf hn x
  conv_rhs at p => rw [tsum_eq_single 0 (fun n h => by rw [F.atInt n h,zero_mul])]
  simp only [Int.cast_zero, fourier_zero, mul_one, F.unit] at p
  have sm : Summable (fun n : ℤ => f (x+n)) := by
    by_contra j
    rw [tsum_eq_zero_of_not_summable j] at p
    exact zero_ne_one p
  exact p ▸ sm.hasSum

lemma wrong_bounds (d : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    0 ≤ wrong d f x ∧ wrong d f x ≤ ‖f x‖ := by
  unfold wrong
  have q := abs_le.mp (Complex.abs_re_le_norm (f x))
  by_cases j : x ∈ stripes d
  · rw [indicator_of_mem j, indicator_of_mem (outside j)]
    constructor
    · exact sub_nonneg.mpr (le_max_left _ _)
    · rw [sub_le_iff_le_add]
      exact max_le (by linarith [norm_nonneg (f x)]) (by linarith [q.1])
  rw [indicator_of_notMem j,sub_zero]
  by_cases e : d < |x|
  · rw [indicator_of_mem (show x ∈ {u : ℝ | d < |u|} from e)]
    exact ⟨le_max_right _ _,max_le q.2 (norm_nonneg _)⟩
  rw [indicator_of_notMem (show x ∉ {u : ℝ | d < |u|} from e)]
  exact ⟨le_rfl,norm_nonneg _⟩

lemma stacked_nn (d : ℝ) (f : ℝ → ℂ) (x : ℝ) : 0 ≤ stacked d f x :=
  tsum_nonneg fun n => (wrong_bounds d f (x+n)).1

lemma wrong_sum (F : UnitBand f) (d x : ℝ) :
    Summable (fun n : ℤ => wrong d f (x+n)) := by
  apply (F.samples x).summable.norm.of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (wrong_bounds _ _ _).1]
  exact (wrong_bounds _ _ _).2

lemma ledger (F : UnitBand f) (hd : 0 < d) (hu : d < 1/2) :
    Integrable (wrong d f) ∧ (∫ x, wrong d f x) = excess d f := by
  let E := {x : ℝ | d < |x|}
  have ms : MeasurableSet (stripes d) := measurable_fract measurableSet_Ioo
  have es : MeasurableSet E := (isOpen_lt continuous_const continuous_id.abs).measurableSet
  have a : Integrable (E.indicator (fun x => max (f x).re 0)) := F.int.re.pos_part.indicator es
  have b : Integrable ((stripes d).indicator (fun x => (f x).re)) := F.int.re.indicator ms
  obtain ⟨_,hb,hf⟩ := F.decay
  have pos : 0 < (𝓕 f 0).re := by rw [F.unit]; exact zero_lt_one
  refine ⟨a.sub b,?_⟩
  unfold wrong
  rw [integral_sub a b,integral_indicator es,integral_indicator ms,
    mass F.cont F.int hb hf F.atInt pos hd hu.le,F.unit,Complex.one_re,mul_one]
  rfl

lemma foldMiddle (g : ℝ → ℝ) (hg : Integrable g) :
    (∫ x in Ioc (-(1/2:ℝ)) (1/2), ∑' n : ℤ, g (x+n)) = ∫ x, g x := by
  have eq (u : ℝ → ℝ) (i : Integrable u) :
      HasSum (fun n : ℤ => ∫ x in Ioc (-(1/2:ℝ)) (1/2), u (x+n)) (∫ x, u x) := by
    simp_rw [← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2),
      intervalIntegral.integral_comp_add_right]
    have q := i.hasSum_intervalIntegral (-(1/2:ℝ))
    convert q using 2
    ring_nf
  have hn := (eq _ hg.norm).summable
  exact (integral_tsum_of_summable_integral_norm
    (F := fun n : ℤ => fun x : ℝ => g (x+n))
    (fun n => (hg.comp_add_right (n:ℝ)).integrableOn) hn).symm.trans (eq g hg).tsum_eq

theorem foldedExcess (F : UnitBand f) (hd : 0 < d) (hu : d < 1/2) :
    IntegrableOn (stacked d f) (Ioc (-(1/2:ℝ)) (1/2)) ∧
    (∫ x in Ioc (-(1/2:ℝ)) (1/2), stacked d f x) = excess d f := by
  obtain ⟨iw,ew⟩ := ledger F hd hu
  refine ⟨?_,(foldMiddle _ iw).trans ew⟩
  have p : 0 < ∫ x, ‖f x‖ := by
    by_contra! z
    have j := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg (f x)) F.int.norm).mp
      (le_antisymm z (integral_nonneg fun x => norm_nonneg (f x)))
    have v : f =ᵐ[volume] (0 : ℝ → ℂ) := by
      filter_upwards [j] with x hx
      exact norm_eq_zero.mp hx
    have u := F.unit
    rw [Real.fourier_real_eq_integral_exp_smul] at u
    have nn : (∫ x, Complex.exp (↑(-2*π*x*(0:ℝ)) * Complex.I) • f x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [v] with x hx
      simp [hx]
    exact zero_ne_one (nn.symm.trans u)
  have good (g : ℝ → ℝ) (ig : Integrable g) (pg : 0 < ∫ x, g x) :
      IntegrableOn (fun x => ∑' n : ℤ, g (x+n)) (Ioc (-(1/2:ℝ)) (1/2)) := by
    by_contra ne
    exact pg.ne' ((foldMiddle g ig).symm.trans (integral_undef ne))
  have a := good _ F.int.norm p
  have b := good (fun x => wrong d f x + ‖f x‖) (iw.add F.int.norm) (by
    rw [integral_add iw F.int.norm]
    exact add_pos_of_nonneg_of_pos (integral_nonneg fun x => (wrong_bounds _ _ x).1) p)
  have he : (fun x => ∑' n : ℤ, (wrong d f (x+n) + ‖f (x+n)‖)) =
      fun x => stacked d f x + ∑' n : ℤ, ‖f (x+n)‖ := by
    funext x
    exact (wrong_sum F d x).tsum_add (F.samples x).summable.norm
  rw [he] at b
  have diff := b.sub a
  have he' : stacked d f = (fun x => stacked d f x + ∑' n : ℤ, ‖f (x+n)‖) -
      (fun x => ∑' n : ℤ, ‖f (x+n)‖) := by
    funext x
    exact (add_sub_cancel_right _ _).symm
  rw [he']
  exact diff

#print axioms foldedExcess
end
end ConjectureLab.Brocard.Spill
