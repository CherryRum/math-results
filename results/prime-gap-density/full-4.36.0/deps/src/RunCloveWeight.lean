import RunCloveDiagonal
import RunThymeBump
import PrimeGaps07998.MajorantProof
import PrimeGaps07998.TailPairs

/-! A positive convolution kernel with mass one, radius one and maximum arbitrarily close to one. -/
noncomputable section
namespace LocalLegendre.RunClove
open Finset Filter MeasureTheory PrimeGaps
open scoped Topology Classical ContDiff ComplexConjugate Real ArithmeticFunction
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {m : ℝ → ℂ} {T D E c h : ℝ} {S : Finset ℕ} {b x : ℕ → ℝ}
open PrimeGaps.PositiveSide
variable {k : ℝ → ℂ}
open Wings Real
variable {r n H M N : ℕ} {δ ε : ℝ}
variable {B : ℝ}

open RunThyme

structure Weight (m : ℝ → ℂ) (B : ℝ) : Prop where
  test : Test m
  nonneg : ∀ u, 0 ≤ (m u).re
  real : ∀ u, (m u).im = 0
  bound : ∀ u, (m u).re ≤ B
  endpt : ∀ u, 1 ≤ |u| → m u = 0
  mass : L1 m = 1
  spectral : ∀ T : ℝ, 0 < T → positive (dilate m T)

theorem bump_nonneg (φ : ContDiffBump (0:ℝ)) (u : ℝ) : 0 ≤ bump φ u := by
  change 0 ≤ ∫ y, φ.normed volume y * φ.normed volume (u-y)
  exact integral_nonneg fun _ => mul_nonneg (φ.nonneg_normed _) (φ.nonneg_normed _)

theorem choose_weight (v : 1 < B) : ∃ m, Weight m B := by
  have p : 0 < B := by linarith
  let φ : ContDiffBump (0:ℝ) := ⟨1/(2*B),1/2,by positivity,by
    rw [div_lt_iff₀ (by positivity)]
    linarith⟩
  have h : 2*φ.rOut = 1 := by norm_num [φ]
  have j : 1/(2*φ.rIn) = B := by dsimp [φ]; field_simp
  refine ⟨freq (bump φ),⟨Complex.ofRealCLM.contDiff.comp (bump_smooth φ),
    (bump_compact φ).comp_left (g:=Complex.ofReal) Complex.ofReal_zero⟩,
    bump_nonneg φ,fun _ => rfl,fun u => (bump_max φ u).trans_eq j,?_,?_,?_⟩
  · intro u g
    rw [freq,bump_end φ (by rwa [h]),Complex.ofReal_zero]
  · unfold L1
    simp only [freq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bump_nonneg φ _),bump_area]
  intro T ht t
  rw [rt,transform_dilate _ ht,Fourier.ft_rescale,RunThyme.bump_ft]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_mul,add_zero,sub_zero]
  exact ⟨trivial,mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _)⟩

theorem Weight.absolute (hm : Weight m B) (y : ℝ) : ‖m y‖ = (m y).re := by
  have e : m y = ((m y).re : ℂ) := by
    apply Complex.ext
    · rfl
    exact hm.real _
  exact (congrArg norm e).trans (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hm.nonneg _)])

#print axioms bump_nonneg
#print axioms choose_weight
#print axioms Weight.absolute
end LocalLegendre.RunClove
