import RunCloveGram
import PrimeGaps07998.PoleIntegral
import PrimeGaps07998.PowerBoxes
import Gamma
import Digamma

/-! For a nonnegative test supported strictly to the right of zero, both the
arithmetic term and the archimedean term have favourable signs, however close the support is to zero. -/
noncomputable section
namespace LocalLegendre.RunClove
open Finset Filter MeasureTheory PrimeGaps
open scoped Topology Classical ContDiff ComplexConjugate Real ArithmeticFunction
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {m : ℝ → ℂ} {T D E c h : ℝ} {S : Finset ℕ} {b x : ℕ → ℝ}
open PrimeGaps.PositiveSide
variable {k : ℝ → ℂ}


theorem arch_sign (hk : Test k) (hs : RightSided k) (p : ∀ u, 0 ≤ (k u).re) :
    (arch k).re ≤ 0 := by
  have g := Complex.hasSum_re (angular_series hk (hs 0 le_rfl) gammaControl gammaSeries)
  refine hasSum_le (fun j => ?_) g hasSum_zero
  rw [gap_inv hk hs (pos j),Complex.neg_re]
  change -(∫ u : ℝ, k u * ↑(Real.exp (-(2*index j)*u))).re ≤ 0
  apply neg_nonpos.mpr
  let f := fun u : ℝ => k u * (Real.exp (-(2*index j)*u) : ℂ)
  have l : Integrable f :=
    (hk.diff.continuous.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport
        hk.supp.mul_right
  refine le_trans ?_ (integral_re l).le
  apply integral_nonneg
  intro u
  change 0 ≤ (f u).re
  simp only [f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (p _) (Real.exp_pos _).le

theorem prime_sign (p : ∀ u, 0 ≤ (k u).re) :
    0 ≤ (∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) *
      (k (Real.log n) + k (-Real.log n))).re := by
  let f := fun n : ℕ => ((Λ n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n))
  change 0 ≤ (∑' n, f n).re
  by_cases s : Summable f
  · rw [Complex.re_tsum s]
    refine tsum_nonneg fun n => ?_
    simp only [f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero]
    exact mul_nonneg (Wings.wt_nonneg n) (add_nonneg (p _) (p _))
  simp [tsum_eq_zero_of_not_summable s]

theorem poles_only (hk : Test k) (hs : RightSided k) (p : ∀ u, 0 ≤ (k u).re) :
    (weilRHS k).re ≤ ‖transform k (Complex.I/2)‖+‖transform k (-Complex.I/2)‖ := by
  have v := arch_sign hk hs p
  unfold arch at v
  rw [weilRHS,Complex.add_re,Complex.sub_re,Complex.add_re]
  linarith only [v,prime_sign p,Complex.re_le_norm (transform k (Complex.I/2)),
    Complex.re_le_norm (transform k (-Complex.I/2))]

theorem shift_pole (hm : Test m) (ht : 1 ≤ T) (r : ℝ) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖transform (translate (dilate m T) r) s‖ ≤ (poleCost m/T)*Real.exp |r| := by
  rw [transform_translate,norm_mul,Complex.norm_exp]
  refine mul_le_mul (hm.pole_bound ht hs) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (div_nonneg (poleCost_pos _) (by linarith))
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) hs

theorem positive_shift (hm : Test m) (ht : 1 ≤ T) (p : ∀ u, 0 ≤ (m u).re)
    (endpt : ∀ u, 1 ≤ |u| → m u = 0) (left : 1 ≤ T*h) :
    readout (dilate m T) h ≤ 2*poleCost m*Real.exp |h|/T := by
  have u : 0 < T := by linarith
  have y : RightSided (translate (dilate m T) (-h)) := by
    intro t v
    apply endpt
    apply le_trans _ (neg_le_abs _)
    linarith only [left,mul_nonpos_of_nonneg_of_nonpos u.le v]
  have g := poles_only ((hm.scale u).shift (-h)) y (fun _ => p _)
  refine g.trans ((add_le_add (shift_pole hm ht (-h) (by norm_num : ‖Complex.I/2‖ ≤ 1))
    (shift_pole hm ht (-h) (by norm_num : ‖-Complex.I/2‖ ≤ 1))).trans_eq ?_)
  rw [abs_neg]
  ring

#print axioms arch_sign
#print axioms prime_sign
#print axioms poles_only
#print axioms shift_pole
#print axioms positive_shift
end LocalLegendre.RunClove
