import RunTulsiKernel

/-! Variable-width Gram matrix on the ordinates, with a separate reference vector. -/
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

variable (F : ℕ → ContDiffBump (0:ℝ))

theorem cosines (hr : RealWeil) (h : ℝ) :
    HasSum (fun ρ : StripZero => (mult ρ:ℝ) * (ampAt φ ρ.val.im * ampAt ψ ρ.val.im) *
      Real.cos (ρ.val.im*h)) (readout (kernel φ ψ) h) := by
  have hm := smooth_test φ ψ
  have e := Complex.hasSum_re (hr.translate_sum (hm.diff.of_le (by simp)) hm.supp (-h))
  apply e.congr_fun
  intro ρ
  rw [zeroTerm,transform_translate,product,
    show -Complex.I * (ρ.val.im:ℂ) * ((↑(-h)):ℂ) =
        ((↑(ρ.val.im*h)):ℂ) * Complex.I by push_cast;ring]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,Complex.ofReal_re,zero_mul,sub_zero,mul_assoc]

theorem swap (hr : RealWeil) (h : ℝ) :
    readout (kernel φ ψ) (-h) = readout (kernel ψ φ) h := by
  apply (cosines φ ψ hr (-h)).unique
  simpa only [mul_neg,Real.cos_neg,mul_comm (ampAt φ _) (ampAt ψ _)] using cosines ψ φ hr h

theorem pointwise (S : Finset ℕ) (b x a : ℕ → ℝ) (c u t w : ℝ) (p : 0 ≤ w) :
    2*c*(∑ i ∈ S, b i * (w*(a i*u)*Real.cos (t*x i))) ≤ c^2 * (w*(u*u)*Real.cos (t*0)) +
      ∑ i ∈ S, b i * ∑ j ∈ S, b j * (w*(a i*a j)*Real.cos (t*(x i-x j))) := by
  have y := trig S (fun i => b i*a i) x t
  have l : (∑ i ∈ S, b i * (w*(a i*u)*Real.cos (t*x i))) =
      (w*u)*(∑ i ∈ S, b i*a i * Real.cos (t*x i)) := by
    rw [mul_sum];exact sum_congr rfl fun _ _ => by ring
  have z : (∑ i ∈ S, b i * ∑ j ∈ S, b j * (w*(a i*a j)*Real.cos (t*(x i-x j)))) =
      w*(∑ i ∈ S, b i*a i * ∑ j ∈ S, b j*a j * Real.cos (t*(x i-x j))) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,← mul_assoc w,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [z,y,l,mul_zero,Real.cos_zero]
  linarith only [mul_nonneg p (sq_nonneg (c*u - ∑ i ∈ S, b i*a i * Real.cos (t*x i))),
    mul_nonneg p (sq_nonneg (∑ i ∈ S, b i*a i * Real.sin (t*x i)))]

theorem gram (hr : RealWeil) (S : Finset ℕ) (b x : ℕ → ℝ) (c : ℝ) :
    2*c*(∑ i ∈ S, b i * readout (kernel (F i) φ) (x i)) ≤ c^2 * readout (kernel φ φ) 0 +
      ∑ i ∈ S, b i * ∑ j ∈ S, b j * readout (kernel (F i) (F j)) (x i-x j) := by
  have l := hasSum_sum (s:=S) (fun i _ => (cosines (F i) φ hr (x i)).mul_left (b i))
  have r := hasSum_sum (s:=S) (fun i _ => (hasSum_sum (s:=S)
    (fun j _ => (cosines (F i) (F j) hr (x i-x j)).mul_left (b j))).mul_left (b i))
  refine hasSum_le (fun ρ => ?_) (l.mul_left (2*c)) (((cosines φ φ hr 0).mul_left (c^2)).add r)
  exact pointwise S b x (fun i => ampAt (F i) ρ.val.im) c (ampAt φ ρ.val.im)
    ρ.val.im _ (Nat.cast_nonneg _)

#print axioms cosines
#print axioms swap
#print axioms pointwise
#print axioms gram
end LocalLegendre.RunTulsi
