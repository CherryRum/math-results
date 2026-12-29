import PrimeGaps07998.RightWeil

/-! A global Gram inequality. Each translate uses the same spectral measure.
Locations, weights, and number of points are arbitrary and need not be fixed in a limit. -/
noncomputable section
namespace LocalLegendre.RunClove
open Finset Filter MeasureTheory PrimeGaps
open scoped Topology Classical ContDiff ComplexConjugate Real ArithmeticFunction
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {m : ℝ → ℂ} {T D E c h : ℝ} {S : Finset ℕ} {b x : ℕ → ℝ}

def positive (m : ℝ → ℂ) :=
  ∀ t : ℝ, (rt m t).im = 0 ∧ 0 ≤ (rt m t).re

def readout (m : ℝ → ℂ) (h : ℝ) := (weilRHS (translate m (-h))).re

def charge (m : ℝ → ℂ) (ρ : StripZero) := (mult ρ:ℝ)*(rt m ρ.val.im).re

theorem readout_sum (hr : RealWeil) (hm : Test m) (hp : positive m) (h : ℝ) :
    HasSum (fun ρ : StripZero => charge m ρ * Real.cos (ρ.val.im*h)) (readout m h) := by
  have e := Complex.hasSum_re (hr.translate_sum (hm.diff.of_le (by simp)) hm.supp (-h))
  apply e.congr_fun
  intro ρ
  have f := (hp ρ.val.im).1
  change (transform m ρ.val.im).im = 0 at f
  rw [zeroTerm,transform_translate,
    show -Complex.I * (ρ.val.im:ℂ) * ((↑(-h)):ℂ) =
        ((↑(ρ.val.im*h)):ℂ) * Complex.I by push_cast;ring]
  simp only [charge,rt,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.exp_ofReal_mul_I_re,f,zero_mul,sub_zero,mul_assoc]

theorem reflected (hr : RealWeil) (hm : Test m) (hp : positive m) (h : ℝ) :
    readout m (-h) = readout m h := by
  apply (readout_sum hr hm hp (-h)).unique
  simpa only [mul_neg,Real.cos_neg] using readout_sum hr hm hp h

theorem trig (S : Finset ℕ) (b x : ℕ → ℝ) (t : ℝ) :
    ∑ i ∈ S, b i * ∑ j ∈ S, b j * Real.cos (t*(x i-x j)) =
      (∑ i ∈ S, b i * Real.cos (t*x i))^2 + (∑ i ∈ S, b i * Real.sin (t*x i))^2 := by
  rw [sq,sq,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_sub,Real.cos_sub]
  ring

theorem gram (hr : RealWeil) (hm : Test m) (hp : positive m)
    (S : Finset ℕ) (b x : ℕ → ℝ) (c : ℝ) :
    2*c*(∑ i ∈ S, b i * readout m (x i)) ≤ c^2 * readout m 0 +
      ∑ i ∈ S, b i * ∑ j ∈ S, b j * readout m (x i-x j) := by
  have l := hasSum_sum (s:=S) (fun i _ => (readout_sum hr hm hp (x i)).mul_left (b i))
  have r := hasSum_sum (s:=S) (fun i _ => (hasSum_sum (s:=S)
    (fun j _ => (readout_sum hr hm hp (x i-x j)).mul_left (b j))).mul_left (b i))
  refine hasSum_le (fun ρ => ?_) (l.mul_left (2*c)) (((readout_sum hr hm hp 0).mul_left (c^2)).add r)
  have p : 0 ≤ charge m ρ := mul_nonneg (Nat.cast_nonneg _) (hp _).2
  simp only [mul_zero,Real.cos_zero,mul_one,
    mul_left_comm (b _) (charge m ρ),← mul_sum,trig]
  linarith only [mul_nonneg p (sq_nonneg (c - ∑ i ∈ S, b i * Real.cos (ρ.val.im*x i))),
    mul_nonneg p (sq_nonneg (∑ i ∈ S, b i * Real.sin (ρ.val.im*x i)))]

#print axioms readout_sum
#print axioms reflected
#print axioms trig
#print axioms gram
end LocalLegendre.RunClove
