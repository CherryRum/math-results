import Conjectures.Goldbach.LocalLegendreRunQuarterPlan

/-! Interpolation in the depth d makes the exponent check linear at each endpoint. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunQuarter
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def fits (p q d : ℝ) :=
  splitRange p q ∨ (equalRange p q ∧ d ≤ 24/100)

def tariff (w p d : ℝ) :=
  max (2*d*p) (w+RunTwoScale.rateAt (1-d)*p)

theorem ledger {p q d : ℝ} (s : fits p q d) (a : 16/100 ≤ d) (b : d ≤ 41/100) :
    tariff (741/1000) p d + tariff (100001/100000) q d ≤ 399/100*d := by
  unfold tariff RunTwoScale.rateAt
  have l : ∀ A B C D E : ℝ,
      A+C ≤ E → A+D ≤ E → B+C ≤ E → B+D ≤ E → max A B + max C D ≤ E := by
    intro A B C D E i j k m
    rcases max_choice A B with e|e <;> rcases max_choice C D with t|t <;> rw [e,t] <;> assumption
  have plane (x y z w : ℝ) (hx : x ≤ d) (hy : d ≤ y)
      (u : x*z+w ≤ 0) (v : y*z+w ≤ 0) : d*z+w ≤ 0 := by
    rcases le_total z 0 with e|e
    · linarith only [u,mul_le_mul_of_nonpos_right hx e]
    linarith only [v,mul_le_mul_of_nonneg_right hy e]
  rcases s with ⟨u,v,w,x⟩|⟨⟨r,u,v⟩,w⟩
  · by_cases t : 1-d ≤ 3/4
    · rw [ite_eq_left t]
      apply l
      · linarith only [plane (25/100) (41/100) (2*p+2*q-399/100) 0 (by linarith) b (by linarith) (by linarith)]
      · linarith only [plane (25/100) (41/100) (2*p+2*q-399/100) (100001/100000-q) (by linarith) b (by linarith) (by linarith)]
      · linarith only [plane (25/100) (41/100) (2*p+2*q-399/100) (741/1000-p) (by linarith) b (by linarith) (by linarith)]
      · linarith only [plane (25/100) (41/100) (2*p+2*q-399/100) (741/1000+100001/100000-p-q) (by linarith) b (by linarith) (by linarith)]
    rw [ite_eq_right t]
    apply l
    · linarith only [plane (16/100) (25/100) (2*p+2*q-399/100) 0 a (by linarith) (by linarith) (by linarith)]
    · linarith only [plane (16/100) (25/100) (2*p+6*q-399/100) (100001/100000-2*q) a (by linarith) (by linarith) (by linarith)]
    · linarith only [plane (16/100) (25/100) (6*p+2*q-399/100) (741/1000-2*p) a (by linarith) (by linarith) (by linarith)]
    · linarith only [plane (16/100) (25/100) (6*p+6*q-399/100) (741/1000+100001/100000-2*p-2*q) a (by linarith) (by linarith) (by linarith)]
  rw [ite_eq_right (by linarith : ¬1-d ≤ 3/4)]
  apply l
  · linarith only [plane (16/100) (24/100) (2*p+2*q-399/100) 0 a w (by linarith) (by linarith)]
  · linarith only [plane (16/100) (24/100) (2*p+6*q-399/100) (100001/100000-2*q) a w (by linarith) (by linarith)]
  · linarith only [plane (16/100) (24/100) (6*p+2*q-399/100) (741/1000-2*p) a w (by linarith) (by linarith)]
  · linarith only [plane (16/100) (24/100) (6*p+6*q-399/100) (741/1000+100001/100000-2*p-2*q) a w (by linarith) (by linarith)]

#print axioms ledger
end LocalLegendre.RunQuarter
