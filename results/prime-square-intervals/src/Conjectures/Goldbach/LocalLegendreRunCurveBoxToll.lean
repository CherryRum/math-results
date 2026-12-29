import Conjectures.Goldbach.LocalLegendreRunCurveBoxDivide

/-! A uniform divisor and logarithm envelope for all the reduced moduli. -/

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

structure Smooth (M : ℕ) (s : ℝ) : Prop where
  one : 1 ≤ s
  div : ∀ k : ℕ, 1 ≤ k → k ≤ M → (k.divisors.card:ℝ) ≤ s
  lg : ∀ k : ℕ, 1 ≤ k → k ≤ M → 1+Real.log k ≤ s

def bill (M e h : ℕ) (s : ℝ) := 10*s^4*Real.sqrt M * e.gcd h

theorem bill_nn (M e h : ℕ) (s : ℝ) : 0 ≤ bill M e h s := by unfold bill;positivity

theorem reduced_gcd (p : 0 < e) (u : g ∣ e) (j : g ∣ h) :
    Real.sqrt ((e/g).gcd (h/g)) ≤ (e.gcd h:ℝ) := by
  have d : (e/g).gcd (h/g) ≤ e.gcd h :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ p) (Nat.dvd_gcd
      ((Nat.gcd_dvd_left ..).trans (Nat.div_dvd_of_dvd u))
      ((Nat.gcd_dvd_right ..).trans (Nat.div_dvd_of_dvd j)))
  have z : 1 ≤ (e.gcd h:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left h p
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,(Nat.cast_le.mpr d).trans (by nlinarith)⟩

theorem toll_bound (n : Smooth M s) (p : 0 < e) (m : e ≤ M)
    (u : g ∣ e) (j : g ∣ h) :
    RunShiftGrid.toll (e/g) (-((h/g:ℕ):ℤ)) ≤ bill M e h s := by
  have a : 1 ≤ e/g := Nat.div_pos (Nat.le_of_dvd p u) (Nat.pos_of_dvd_of_pos u p)
  have f := (Nat.div_le_self e g).trans m
  have t := n.div _ a f
  have k := n.lg _ a f
  have w := Real.log_nonneg (show 1 ≤ ((e/g:ℕ):ℝ) by exact_mod_cast a)
  have b : 0 < s := zero_lt_one.trans_le n.one
  have v : 3+2*log ((e/g:ℕ):ℝ) ≤ 5*s := by linarith
  have y := reduced_gcd p u j
  unfold RunShiftGrid.toll RunShiftGrid.rate bill
  rw [Int.natAbs_neg,Int.natAbs_natCast]
  apply le_trans _ (le_of_eq (show (5*s)*(s*e.gcd h*Real.sqrt M)*(2*(s*s)) =
      10*s^4*Real.sqrt M*e.gcd h by ring))
  gcongr

#print axioms bill_nn
#print axioms reduced_gcd
#print axioms toll_bound
end LocalLegendre.RunCurveBox
