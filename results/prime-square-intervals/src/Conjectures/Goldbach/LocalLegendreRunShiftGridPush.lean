import Conjectures.Goldbach.LocalLegendreRunShiftGridSampling
import Conjectures.Goldbach.LocalLegendreRunShiftGridRecover

/-! Moving the frequencies of a polynomial and measuring the cost by sums over the new fibers. -/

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

variable {ι : Type*} {P L : ℕ} {δ : ℝ}

def batch (F : Finset ι) (q : ι → ℕ) (b : ι → ℂ) (m : ℕ) :=
  ∑ i ∈ F with q i = m,b i

def energy (F : Finset ι) (q : ι → ℕ) (b : ι → ℂ) (P : ℕ) (δ : ℝ) :=
  ∑ m ∈ Icc 1 P, (‖batch F q b m‖^2 + (2*δ*(F.filter (fun i => q i = m)).card)^2)

theorem bin_square (S : Finset ι) (b x : ι → ℂ) (A : Finset ℕ) (_z : 0 ≤ δ) (v : δ ≤ 1/2)
    (u : ∀ i ∈ S, ‖x i‖ ≤ δ) (w : ∀ i ∈ S, ‖b i‖ ≤ 1) :
    ‖∑ i ∈ S,b i*polys A (x i)‖^2 ≤
    2*(‖∑ i ∈ S,b i‖^2+(2*δ*S.card)^2) := by
  let c : ℂ := if 0 ∈ A then 1 else 0
  have l : ‖c‖ ≤ 1 := by unfold c; split <;> simp
  have h : ‖∑ i ∈ S,b i*polys A (x i)‖ ≤ ‖∑ i ∈ S,b i‖ + 2*δ*S.card := by
    apply (norm_le_norm_add_norm_sub' (∑ i ∈ S,b i*polys A (x i)) ((∑ i ∈ S,b i)*c)).trans
    apply add_le_add
    · rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) l
    rw [sum_mul,←sum_sub_distrib]
    apply (norm_sum_le ..).trans
    rw [mul_comm (2*δ),←nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro i r
    rw [←mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (w i r)).trans (powers_close (u i r) v A)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  nlinarith only [sq_nonneg (‖∑ i ∈ S,b i‖ - 2*δ*S.card)]

theorem move_cost (F : Finset ι) (q : ι → ℕ) (b x : ι → ℂ) (A : Finset ℕ) (p : 1 ≤ P)
    (s : ∀ i ∈ F,q i ∈ Icc 1 P) (z : 0 ≤ δ) (v : δ ≤ 1/2)
    (u : ∀ i ∈ F, ‖x i‖ ≤ δ) (w : ∀ i ∈ F, ‖b i‖ ≤ 1) :
    ∑ j ∈ range L, ‖∑ i ∈ F,b i * phase j (q i) * polys A (x i)‖^2 ≤
      tax L P * (2 * energy F q b P δ) := by
  let a := batch F q (fun i => b i*polys A (x i))
  have e (j : ℕ) : ∑ i ∈ F,b i * phase j (q i) * polys A (x i) =
      ∑ m ∈ Icc 1 P, a m * phase j m := by
    rw [←sum_fiberwise_of_maps_to s]
    apply sum_congr rfl
    intro m _
    unfold a batch
    rw [sum_mul]
    apply sum_congr rfl
    intro i r
    rw [(mem_filter.mp r).2,mul_right_comm]
  simp_rw [e]
  apply (sampling L P p a).trans
  apply mul_le_mul_of_nonneg_left _ (tax_nn ..)
  unfold energy
  rw [mul_sum]
  exact sum_le_sum fun m _ => bin_square (F.filter (fun i => q i=m)) b x A z v
    (fun i h => u i (mem_filter.mp h).1) (fun i h => w i (mem_filter.mp h).1)

#print axioms bin_square
#print axioms move_cost
end LocalLegendre.RunShiftGrid
