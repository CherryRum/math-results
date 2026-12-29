import Conjectures.Goldbach.LocalLegendreRunQuarterPower

/-! Abel summation in the norm given by the sum over all sampling times. The prefix endpoint is common. -/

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

variable {ι : Type*} {l r : ℕ} {B : ℝ}

def total (J : Finset ι) (f : ι → ℕ → ℂ) (l r : ℕ) :=
  ∑ j ∈ J, ‖∑ n ∈ Icc l r, f j n‖

theorem average (J : Finset ι) (f : ι → ℕ → ℂ) (u : l ≤ r)
    (K : ∀ b ∈ Icc l r, total J f l b ≤ B) (w : ℕ → ℝ)
    (p : ∀ n ∈ Icc l r, 0 ≤ w n)
    (a : ∀ m ∈ Icc l r, ∀ n ∈ Icc l r, m ≤ n → w n ≤ w m) :
    total J (fun j n => (w n:ℂ)*f j n) l r ≤ w l * B := by
  induction r, u using Nat.le_induction generalizing w with
  | base =>
    have z := p l (mem_Icc.mpr ⟨le_rfl,le_rfl⟩)
    have k := K l (mem_Icc.mpr ⟨le_rfl,le_rfl⟩)
    unfold total at *
    simp only [Icc_self,sum_singleton,norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg z,
      ←mul_sum] at k ⊢
    exact mul_le_mul_of_nonneg_left k z
  | succ r u ih =>
    have sub : Icc l r ⊆ Icc l (r+1) :=
      fun _ e => mem_Icc.mpr ⟨(mem_Icc.mp e).1,Nat.le_succ_of_le (mem_Icc.mp e).2⟩
    have e : r+1 ∈ Icc l (r+1) := mem_Icc.mpr ⟨by omega,le_rfl⟩
    let g := fun n => w n-w (r+1)
    have t := ih (fun b i => K b (sub i)) g
      (fun n i => sub_nonneg.mpr (a n (sub i) _ e (mem_Icc.mp (sub i)).2))
      (fun m x n y h => sub_le_sub (a m (sub x) n (sub y) h) le_rfl)
    have v := mul_le_mul_of_nonneg_left (K _ e) (p _ e)
    have h : total J (fun j n => (w n:ℂ)*f j n) l (r+1) ≤
        total J (fun j n => (g n:ℂ)*f j n) l r + w (r+1) * total J f l (r+1) := by
      unfold total
      rw [mul_sum,←sum_add_distrib]
      apply sum_le_sum
      intro j _
      have eq : (∑ n ∈ Icc l (r+1), (w n:ℂ)*f j n) =
          (∑ n ∈ Icc l r, (g n:ℂ)*f j n) + (w (r+1):ℂ)*(∑ n ∈ Icc l (r+1), f j n) := by
        simp only [sum_Icc_succ_top (Nat.le_succ_of_le u), g, Complex.ofReal_sub,
          sub_mul,sum_sub_distrib,←mul_sum]
        ring
      rw [eq]
      apply (norm_add_le _ _).trans
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p _ e)]
    apply h.trans
    apply (add_le_add t v).trans
    unfold g
    exact le_of_eq (by ring)

#print axioms average
end LocalLegendre.RunShiftGrid
