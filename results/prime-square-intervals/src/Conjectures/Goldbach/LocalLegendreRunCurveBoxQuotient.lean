import Conjectures.Goldbach.LocalLegendreRunCurveBoxBoundary

/-! Restore the fourth factor exactly, with both inclusive endpoints enforced. -/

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

variable {l r h e q A B a b c D M : ℕ} {X Y : Finset ℕ} {v s : ℝ}

theorem quotient (p : 0 < e) (l r b c h : ℕ) (v : ℝ) :
    ∑ d ∈ Icc l r, (if e*d = b*c+h then tone h v b c else 0) = term l r h e v b c := by
  by_cases z : ∃ d ∈ Icc l r,e*d = b*c+h
  · obtain ⟨d,i,j⟩ := z
    have t : e*l ≤ b*c+h ∧ b*c+h < e*r+1 := by
      rw [←j]
      exact ⟨Nat.mul_le_mul_left _ (mem_Icc.mp i).1,
        Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (mem_Icc.mp i).2)⟩
    rw [sum_eq_single_of_mem d i,ite_eq_left j,term,ite_eq_left t,hit,
      ite_eq_left (show e ∣ b*c+h from ⟨d,j.symm⟩),one_mul]
    intro a _ k
    exact ite_eq_right (fun b => k (Nat.eq_of_mul_eq_mul_left p (b.trans j.symm)))
  have y : ∑ d ∈ Icc l r, (if e*d = b*c+h then tone h v b c else 0) = 0 :=
    sum_eq_zero fun d j => ite_eq_right (fun a => z ⟨d,j,a⟩)
  rw [y,term,hit]
  split
  next t =>
    split
    next g =>
      obtain ⟨d,f⟩ := g
      have u : e*l ≤ e*d := t.1.trans_eq f
      have w : e*d ≤ e*r := by omega
      exact (z ⟨d,mem_Icc.mpr ⟨(Nat.mul_le_mul_left_iff p).mp u,
        (Nat.mul_le_mul_left_iff p).mp w⟩,f.symm⟩).elim
    rw [zero_mul]
  rfl

#print axioms quotient
end LocalLegendre.RunCurveBox
