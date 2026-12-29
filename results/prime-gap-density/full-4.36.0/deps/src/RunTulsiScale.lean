import RunTulsiGram

/-! One diagonal error constant for all radii. -/
noncomputable section
namespace LocalLegendre.RunTulsi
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
variable {G : ℝ} {s : ℕ}
open RunClove RunThyme
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}

def shrink (T : ℝ) : ContDiffBump (0:ℝ) :=
  if p : 0 < T then
    ⟨φ.rIn/T,φ.rOut/T,div_pos φ.rIn_pos p,(div_lt_div_iff_of_pos_right p).mpr φ.rIn_lt_rOut⟩
  else φ

theorem inside (p : 0 < T) : (shrink φ T).rIn = φ.rIn/T := by simp [shrink,p]

theorem outside (p : 0 < T) : (shrink φ T).rOut = φ.rOut/T := by simp [shrink,p]

theorem shrink_eq (p : 0 < T) (x : ℝ) : shrink φ T x = φ (T*x) := by
  rw [ContDiffBump.apply,ContDiffBump.apply,inside φ p,outside φ p,sub_zero,sub_zero,smul_eq_mul,smul_eq_mul,
    div_div_div_cancel_right₀ p.ne',inv_div]
  congr 1
  ring

theorem scaled (p : 0 < T) (x : ℝ) :
    (shrink φ T).normed volume x = T*φ.normed volume (T*x) := by
  have e := Measure.integral_comp_mul_left (fun y : ℝ => φ y) T
  rw [abs_of_pos (inv_pos.mpr p),smul_eq_mul] at e
  simp only [ContDiffBump.normed,shrink_eq φ p,e]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem amp_scaled (p : 0 < T) (t : ℝ) :
    ampAt (shrink φ T) t = ampAt φ (t/T) := by
  have e : transform (freq ((shrink φ T).normed volume)) t =
      (T:ℂ)*transform (dilate (freq (φ.normed volume)) T) t := by
    unfold transform
    rw [← integral_const_mul]
    simp only [freq,scaled φ p,dilate,Complex.ofReal_mul,mul_assoc]
  rw [ampAt,ampAt,e,transform_dilate _ p,← mul_assoc,← Complex.ofReal_mul,
    mul_inv_cancel₀ p.ne',Complex.ofReal_one,one_mul]

theorem diag_eq (hr : RealWeil) (p : 0 < T) :
    readout (kernel (shrink φ T) (shrink φ T)) 0 =
      T * readout (dilate (kernel φ φ) T) 0 := by
  have e (t : ℝ) : rt (dilate (kernel φ φ) T) t = (↑T⁻¹:ℂ) * ↑(ampAt φ (t/T)*ampAt φ (t/T)) := by
    rw [rt,transform_dilate _ p,product]
  have g : RunClove.positive (dilate (kernel φ φ) T) := by
    intro t
    rw [e,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨rfl,mul_nonneg (inv_nonneg.mpr p.le) (mul_self_nonneg _)⟩
  apply (cosines (shrink φ T) (shrink φ T) hr 0).unique
  refine ((readout_sum hr ((smooth_test φ φ).scale p) g 0).mul_left T).congr_fun ?_
  intro ρ
  rw [charge,e,← Complex.ofReal_mul,Complex.ofReal_re,amp_scaled φ p]
  field_simp

theorem uniform_diag (hr : RealWeil) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      readout (kernel (shrink φ T) (shrink φ T)) 0 ≤ T*(1/(2*φ.rIn) * log T+C) := by
  obtain ⟨C,hc,h⟩ := diagonal (smooth_test φ φ) (kernel_nonneg φ φ)
  refine ⟨C,hc,fun T ht => ?_⟩
  have p : 0 < T := zero_lt_one.trans_le ht
  have g : RunClove.positive (dilate (kernel φ φ) T) := by
    intro t
    rw [rt,transform_dilate _ p,product,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨rfl,mul_nonneg (inv_nonneg.mpr p.le) (mul_self_nonneg _)⟩
  rw [diag_eq φ hr p]
  exact mul_le_mul_of_nonneg_left ((h T ht g).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (bounded φ φ 0) (log_nonneg ht)) C)) p.le

#print axioms inside
#print axioms outside
#print axioms shrink_eq
#print axioms scaled
#print axioms amp_scaled
#print axioms diag_eq
#print axioms uniform_diag
end LocalLegendre.RunTulsi
