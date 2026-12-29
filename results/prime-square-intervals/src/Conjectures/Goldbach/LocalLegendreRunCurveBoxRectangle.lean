import Conjectures.Goldbach.LocalLegendreRunCurveBoxToll
import Conjectures.Goldbach.LocalLegendreRunCurveBoxMass

/-! The modular hyperbola over every residue class, with arbitrary common divisors allowed. -/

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

def error (M e h : ℕ) (s : ℝ) := s * bill M e h s

theorem part_bound (n : Smooth M s) (p : 0 < e) (t : e ≤ M) (d : g ∈ e.divisors)
    (x : segment X) (m : X.card ≤ e) (y : segment Y) (h : ℕ) :
    |(∑ c ∈ Y,∑ b ∈ part X e g,hit e h b c) -
      (Y.card:ℝ)*portion e h g X| ≤ bill M e h s := by
  have u := (Nat.mem_divisors.mp d).1
  have gp := Nat.pos_of_dvd_of_pos u p
  unfold portion
  split
  next w =>
    have v := unit_error (Nat.div_pos (Nat.le_of_dvd p u) gp) (h/g)
      (pull_segment gp x) y (pull_modulus gp u x m)
    rw [sum_comm] at v
    simp_rw [pull_sum X gp u w] at v
    exact v.trans (toll_bound n p t u w)
  next w =>
    simp only [zero_part X w,sum_const_zero,mul_zero,sub_zero,abs_zero]
    exact bill_nn ..

def rows (e h : ℕ) (X : Finset ℕ) (c : ℕ) := ∑ b ∈ X,hit e h b c

theorem all_classes (n : Smooth M s) (p : 0 < e) (t : e ≤ M)
    (x : segment X) (m : X.card ≤ e) (h : ℕ) (y : segment Y) :
    |∑ c ∈ Y, (rows e h X c - mass e h X)| ≤ error M e h s := by
  have g (c : ℕ) : rows e h X c =
      ∑ g ∈ e.divisors,∑ b ∈ part X e g,hit e h b c := by
    have w (b : ℕ) (_ : b ∈ X) : b.gcd e ∈ e.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,p.ne'⟩
    exact (sum_fiberwise_of_maps_to w (fun b => hit e h b c)).symm
  simp_rw [g]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mass,mul_sum,sum_comm,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have b := sum_le_card_nsmul e.divisors _ (bill M e h s)
    (fun g d => part_bound n p t d x m y h)
  rw [nsmul_eq_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right (n.div e p t) (bill_nn ..))

#print axioms part_bound
#print axioms all_classes
end LocalLegendre.RunCurveBox
