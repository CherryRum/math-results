import Conjectures.Goldbach.LocalLegendreRunShiftGridCenter
import Conjectures.Goldbach.LocalLegendreRunShiftGridLottery
import Conjectures.Goldbach.LocalLegendreRunShiftGridFibers

/-! A single monotone coefficient multiplier keeps a positive fraction of a large-value set on an integer grid. -/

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

def sample (P : ℕ) (a : ℕ → ℂ) (A : Finset ℕ) (t : ℝ) :=
  ∑ n ∈ Icc 1 P, ((profile P A n:ℂ) * a n) * phase t n

theorem sample_eq (P : ℕ) (a : ℕ → ℂ) (A : Finset ℕ) (t : ℝ) :
    ∑ j ∈ A, column P a t j = sample P a A t := by
  unfold sample column powerSum profile
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [Complex.ofReal_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Complex.ofReal_pow]
  ring

variable {P : ℕ} {S : Finset ℂ} {u W L σ V : ℝ}

theorem move (p : 1 ≤ P) (a : ℕ → ℂ) (t w : ℂ → ℝ)
    (pos : ∀ z ∈ S, 0 ≤ w z) (h : ∀ z ∈ S, |z.re| ≤ 1 ∧ |z.im-t z| ≤ 1) :
    ∃ A : Finset ℕ, ∃ U ⊆ S, (∑ z ∈ S,w z) ≤ 2 * ∑ z ∈ U,w z ∧
      ∀ z ∈ U, (P:ℝ)^z.re * ‖dirichletPoly a P z‖ / 18 ≤ ‖sample P a A (t z)‖ := by
  simp_rw [← sample_eq]
  exact choose_columns (fun z => column P a (t z)) _ _ pos
    (fun z i => witness p a (h z i).1 (h z i).2)

theorem grid (p : 1 ≤ P) (a : ℕ → ℂ) (v : 0 ≤ V)
    (box : ∀ z ∈ S, |z.re| ≤ 1 ∧ σ ≤ z.re ∧ u ≤ z.im ∧ z.im ≤ u+W)
    (unit : ∀ r : ℝ, ((S.filter (fun z => r ≤ z.im ∧ z.im ≤ r+1)).card:ℝ) ≤ L)
    (large : ∀ z ∈ S, V ≤ ‖dirichletPoly a P z‖) :
    ∃ A J : Finset ℕ, (S.card:ℝ) ≤ 2*L*J.card ∧
      ∀ j ∈ J, (j:ℝ) ≤ W ∧ (P:ℝ)^σ * V / 18 ≤ ‖sample P a A (u+j)‖ := by
  obtain ⟨A,U,b,h,e⟩ := move (S := S) p a (fun z => u+bin u z) (fun _ => 1)
    (fun _ _ => zero_le_one) (by
      intro z i
      obtain ⟨g,_,l,_⟩ := box z i
      have m := locate l
      exact ⟨g,abs_le.mpr ⟨by linarith [m.1],by linarith [m.2]⟩⟩)
  refine ⟨A,U.image (bin u),?_,?_⟩
  · simp only [sum_const,nsmul_eq_mul,mul_one] at h
    have q := collect b (fun z i => (box z i).2.2.1) unit
    linarith
  intro j i
  obtain ⟨z,k,rfl⟩ := mem_image.mp i
  obtain ⟨_,r,l,o⟩ := box z (b k)
  refine ⟨by linarith [(locate l).1],le_trans ?_ (e z k)⟩
  exact div_le_div_of_nonneg_right (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p) r) (large z (b k)) v
      (by positivity)) (by norm_num)

#print axioms sample_eq
#print axioms move
#print axioms grid
end LocalLegendre.RunShiftGrid
