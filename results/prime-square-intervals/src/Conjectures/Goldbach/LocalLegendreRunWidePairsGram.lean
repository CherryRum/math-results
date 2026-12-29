import Conjectures.Goldbach.LocalLegendreRunWidePairsNormalize

/-! The weighted Gram sum is dominated by cell energy. This includes pairs lying on opposite sides of every cell boundary. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunWidePairs
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}
open LocalLegendre.RunTandem (loadSq)

open Locality (kernel row_bound)

def squareMass (N : ℝ) (Z : Finset ℂ) (f : ℂ → ℝ) :=
  ∑ j ∈ range (count N), (weight N Z f j)^2

def gram (N : ℝ) (Z : Finset ℂ) (f : ℂ → ℝ) :=
  ∑ z ∈ Z,∑ y ∈ Z,f z*f y*kernel (width N) z y

theorem gram_le {f : ℂ → ℝ} (n : 0 < N) (p : ∀ z ∈ Z, 0 ≤ f z)
    (h : ∀ z ∈ Z, |z.im| ≤ height N) :
    gram N Z f ≤ 16*squareMass N Z f := by
  let m := unit N Z f
  let b (z : ℂ) := weight N Z f (index N z)
  let k := kernel (width N)
  have w : 0 < width N := by unfold width; positivity
  have mp (z : ℂ) (i : z ∈ Z) : 0 ≤ m z := div_nonneg (p z i) (weight_nn p _ _)
  have kp (z y : ℂ) : 0 ≤ k z y := by unfold k kernel; positivity
  have ks (z y : ℂ) : k z y = k y z := by
    unfold k kernel
    rw [show y.im-z.im = -(z.im-y.im) by ring,neg_div,neg_sq]
  have row (z : ℂ) : ∑ y ∈ Z,m y*k z y ≤ 16 := by
    apply le_trans (row_bound Z m w (by norm_num : (0:ℝ) ≤ 2) mp ?_ z) (by norm_num)
    intro u F sub l
    apply normalized p sub
    intro x i y j
    exact abs_le.mpr (by constructor <;> linarith [(l x i).1,(l x i).2,(l y j).1,(l y j).2])
  have g := weighted_kernel_quadratic_le Z m b k mp
    (fun z _ y _ => kp z y) (fun z _ y _ => ks z y)
  have e (z : ℂ) (i : z ∈ Z) : m z * b z = f z := restore p i
  have tot : ∑ z ∈ Z,f z * b z = squareMass N Z f := by
    rw [←sum_fiberwise_of_maps_to (fun z i => inside N (h z i))]
    apply sum_congr rfl
    intro j _
    rw [sq,weight,sum_mul]
    exact sum_congr rfl (fun z i => by unfold b;rw [(mem_filter.mp i).2];rfl)
  unfold gram
  apply le_trans _ (g.trans ?_)
  · exact le_of_eq (sum_congr rfl (fun z i => sum_congr rfl (fun y j => by rw [e z i,e y j])))
  rw [mul_comm,←tot,sum_mul]
  apply sum_le_sum
  intro z i
  rw [sq,←mul_assoc,e z i]
  exact mul_le_mul_of_nonneg_left (row z) (mul_nonneg (p z i) (weight_nn p _ _))

theorem gram_card (n : 0 < N) (h : ∀ z ∈ Z, |z.im| ≤ height N) :
    gram N Z (fun _ => 1) ≤ 16*loadSq (cell N Z) (count N) := by
  simpa [squareMass,weight,loadSq] using gram_le n (f:=fun _ => 1) (fun _ _ => zero_le_one) h

#print axioms gram_le
#print axioms gram_card
end LocalLegendre.RunWidePairs
