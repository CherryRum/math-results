import Conjectures.Goldbach.LocalLegendreRunCurveBoxSegment

/-! The preimage of a horizontal segment under multiplication by a common divisor. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunCurveBox
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {l r h e g q A B a b c D M : ℕ} {X Y : Finset ℕ} {v s : ℝ}

def pull (g : ℕ) (X : Finset ℕ) := (X.filter fun b => g ∣ b).image (fun b => b/g)

theorem mem_pull (p : 0 < g) {x : ℕ} : x ∈ pull g X ↔ g*x ∈ X := by
  constructor
  · intro i
    obtain ⟨b,m,rfl⟩ := mem_image.mp i
    rw [Nat.mul_div_cancel' (mem_filter.mp m).2]
    exact (mem_filter.mp m).1
  exact fun i => mem_image.mpr ⟨g*x,mem_filter.mpr ⟨i,dvd_mul_right ..⟩,Nat.mul_div_cancel_left _ p⟩

theorem pull_segment (p : 0 < g) (x : segment X) : segment (pull g X) :=
  fun _ i _ j _ m n => (mem_pull p).mpr (x _ ((mem_pull p).mp i) _ ((mem_pull p).mp j) _
    (Nat.mul_le_mul_left _ m) (Nat.mul_le_mul_left _ n))

theorem pull_size (p : 0 < g) (x : segment X) :
    (pull g X).card*g < X.card+g := by
  rcases (pull g X).eq_empty_or_nonempty with z|z
  · rw [z,card_empty,zero_mul];omega
  obtain ⟨a,b,i,j,u,t⟩ := endpoints (pull_segment p x) z
  have h := spread x ((mem_pull p).mp i) ((mem_pull p).mp j)
  rw [t,Nat.card_Icc,mul_comm,Nat.mul_sub,Nat.mul_add,Nat.mul_one]
  omega

theorem pull_modulus (p : 0 < g) (d : g ∣ e) (x : segment X) (b : X.card ≤ e) :
    (pull g X).card ≤ e/g := by
  have a := pull_size p x
  by_contra! z
  have f := Nat.mul_le_mul_right g (show e/g+1 ≤ (pull g X).card by omega)
  rw [Nat.add_mul,one_mul,Nat.div_mul_cancel d] at f
  omega

#print axioms mem_pull
#print axioms pull_segment
#print axioms pull_size
#print axioms pull_modulus
end LocalLegendre.RunCurveBox
