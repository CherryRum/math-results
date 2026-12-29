import Conjectures.Goldbach.LocalLegendreRunCurveBoxSegment

/-! A real-valued rectangle discrepancy with the first coordinate restricted to reduced residues. -/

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

open RunShiftGrid (rectangle point boxCount unitCount toll)

def hit (e h b c : ℕ) : ℝ := if e ∣ b*c+h then 1 else 0
def localHit (q h b c : ℕ) : ℝ := if b.Coprime q then hit q h b c else 0
def density (q : ℕ) (X : Finset ℕ) := ((X.filter (fun x => x.Coprime q)).card:ℝ)/q

theorem hit_nn (e h b c : ℕ) : 0 ≤ hit e h b c := by unfold hit;split <;> norm_num

theorem point_eq [NeZero q] (h b c : ℕ) :
    point (-(h:ℤ)) (b:ZMod q) c = (localHit q h b c:ℂ) := by
  have t : (b:ZMod q)*c = -(h:ZMod q) ↔ q ∣ b*c+h := by
    rw [← add_eq_zero_iff_eq_neg,← ZMod.natCast_eq_zero_iff,
      Nat.cast_add,Nat.cast_mul]
  simp only [point,Int.cast_neg,Int.cast_natCast,t, ZMod.isUnit_iff_coprime, localHit,hit]
  split_ifs <;> norm_num <;> tauto

theorem unit_error (q0 : 0 < q) (h : ℕ) (x : segment X) (y : segment Y) (m : X.card ≤ q) :
    |(∑ b ∈ X, ∑ c ∈ Y,localHit q h b c) - (Y.card:ℝ)*density q X| ≤ toll q (-(h:ℤ)) := by
  let : NeZero q := ⟨q0.ne'⟩
  obtain ⟨A,f⟩ := describe x
  obtain ⟨B,g⟩ := describe y
  have first : unitCount q A X.card = ((X.filter (fun x => x.Coprime q)).card:ℂ) := by
    have d := shifted_sum f (fun j => if j.Coprime q then (1:ℂ) else 0)
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one] at d
    rw [d]
    unfold unitCount
    simp only [Int.cast_natCast,←Nat.cast_add,ZMod.isUnit_iff_coprime]
  have second : boxCount q (-(h:ℤ)) A B X.card Y.card =
      ((∑ b ∈ X,∑ c ∈ Y,localHit q h b c:ℝ):ℂ) := by
    rw [shifted_sum f]
    simp_rw [shifted_sum g]
    unfold boxCount
    simp only [Int.cast_natCast,←Nat.cast_add, point_eq, Complex.ofReal_sum]
  have e := rectangle (-(h:ℤ)) A B m Y.card
  rw [second,first] at e
  rw [← Real.norm_eq_abs,←Complex.norm_real]
  unfold density
  simpa only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div, Complex.ofReal_natCast,
    mul_div_assoc] using e

#print axioms hit_nn
#print axioms point_eq
#print axioms unit_error
end LocalLegendre.RunCurveBox
