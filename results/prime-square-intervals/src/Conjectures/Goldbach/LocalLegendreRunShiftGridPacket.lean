import Conjectures.Goldbach.LocalLegendreRunShiftGridDivide
import Conjectures.Goldbach.LocalLegendreRunShiftGridAbel
import Conjectures.Goldbach.LocalLegendreRunShiftGridRiesz

/-! A common divisor and a common prefix suffice for the whole packet of samples. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunShiftGrid
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {X i l b : ℕ} {Y B : ℝ}

def charge (J : Finset ℕ) (u : ℝ) (l b d : ℕ) :=
  ∑ j ∈ J, ‖plain ((l-1)/d+1) (b/d) (u+j)‖

theorem mobius (J : Finset ℕ) (u : ℝ) (p : 1 ≤ l)
    (h : ∀ d ∈ Icc 1 X, charge J u l b d ≤ B) :
    total J (fun j n => inghamDetectorCoeff X n * phase (u+j) n) l b ≤ X*B := by
  let fn := fun (d j : ℕ) => ‖plain ((l-1)/d+1) (b/d) (u+j)‖
  calc
    _ ≤ ∑ j ∈ J, ∑ d ∈ Icc 1 X,fn d j := by
      apply sum_le_sum
      intro j _
      rw [remove X p]
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro d e
      rw [norm_mul,norm_mul,phase,Complex.norm_natCast_cpow_of_pos (mem_Icc.mp e).1]
      simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im,mul_zero,sub_zero,neg_zero,Real.rpow_zero,mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_complex_le d)
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] using
        sum_le_card_nsmul (Icc 1 X) (fun d => ∑ j ∈ J,fn d j) B h

theorem packet (J : Finset ℕ) (u : ℝ) (A : Finset ℕ)
    (x : 1 ≤ X) (h : first X i ≤ last Y i) :
    ∃ b ∈ Icc (first X i) (last Y i), ∃ d ∈ Icc 1 X,
      (∑ j ∈ J, ‖sample (edge i) (coeff X Y i) A (u+j)‖) ≤
        4 * X * charge J u (first X i) b d := by
  let D := Icc (first X i) (last Y i) ×ˢ Icc 1 X
  obtain ⟨⟨b,d⟩,m,hb⟩ := exists_max_image D (fun e => charge J u (first X i) e.1 e.2)
    (Nonempty.product (nonempty_Icc.mpr h) (nonempty_Icc.mpr x))
  obtain ⟨j,k⟩ := mem_product.mp m
  refine ⟨b,j,d,k,?_⟩
  have r : first X i ∈ Icc (first X i) (last Y i) := mem_Icc.mpr ⟨le_rfl,h⟩
  have t := average J (fun j n => inghamDetectorCoeff X n * phase (u+j) n) h
    (fun b' i' => mobius (X := X) J u (support r).1
      (fun d' a => hb (b',d') (mem_product.mpr ⟨i',a⟩))) (mask Y i A)
    (fun _ a => (masks a A).1) (fun _ a _ f o => monotone a f o A)
  simp only [sample_riesz]
  apply t.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (masks r A).2 (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => norm_nonneg _))

#print axioms mobius
#print axioms packet
end LocalLegendre.RunShiftGrid
