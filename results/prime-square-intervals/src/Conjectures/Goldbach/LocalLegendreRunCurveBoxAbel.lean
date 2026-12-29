import Conjectures.Goldbach.LocalLegendreRunCurveBoxSegment

/-! Abel summation with a uniform interval discrepancy and a bound on consecutive steps. -/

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

theorem by_parts {f d : ℕ → ℝ} {E V : ℝ} (_e : 0 ≤ E) (t : 0 ≤ V)
    (disc : ∀ Z : Finset ℕ, segment Z → |∑ j ∈ Z,d j| ≤ E)
    (inc : ∀ j : ℕ, l ≤ j → j+1 ≤ r → |f j-f (j+1)| ≤ V)
    (j : l ≤ a) (k : a ≤ b) (m : b ≤ r) :
    |(∑ i ∈ Icc a b,d i*f i) - (∑ i ∈ Icc a b,d i)*f b| ≤ ((b:ℝ)-a)*V*E := by
  induction b,k using Nat.le_induction with
  | base => simp
  | succ b u ih =>
    have x := ih (by omega)
    have h := mul_le_mul (inc b (by omega) m) (disc _ (segment_icc a b)) (abs_nonneg _) t
    rw [←abs_mul] at h
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)]
    set A := ∑ i ∈ Icc a b, d i*f i
    set C := ∑ i ∈ Icc a b, d i
    rw [show A+d (b+1)*f (b+1)-(C+d (b+1))*f (b+1) =
          A-C*f b + (f b-f (b+1))*C by ring]
    apply (abs_add_le ..).trans
    apply (add_le_add x h).trans
    push_cast
    exact le_of_eq (by ring)

theorem abel {f d : ℕ → ℝ} {E V : ℝ} (e : 0 ≤ E) (t : 0 ≤ V)
    (disc : ∀ Z : Finset ℕ, segment Z → |∑ j ∈ Z,d j| ≤ E)
    (inc : ∀ j : ℕ, l ≤ j → j+1 ≤ r → |f j-f (j+1)| ≤ V)
    (unit : ∀ i, |f i| ≤ 1) (k : segment Y) (m : Y ⊆ Icc l r) :
    |∑ j ∈ Y,d j*f j| ≤ (1+r*V)*E := by
  rcases Y.eq_empty_or_nonempty with z|z
  · rw [z,sum_empty,abs_zero];positivity
  obtain ⟨a,b,p,q,u,z⟩ := endpoints k z
  have v := (mem_Icc.mp (m q)).2
  have h := by_parts e t disc inc (mem_Icc.mp (m p)).1 u v
  have g := mul_le_mul (disc Y k) (unit b) (abs_nonneg _) e
  rw [←abs_mul,mul_one] at g
  rw [←z] at h
  have w : ((b:ℝ)-a)*V*E ≤ r*V*E := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr v)) t) e
  exact (abs_le.mpr (by constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp g).1,(abs_le.mp g).2]))

#print axioms by_parts
#print axioms abel
end LocalLegendre.RunCurveBox
