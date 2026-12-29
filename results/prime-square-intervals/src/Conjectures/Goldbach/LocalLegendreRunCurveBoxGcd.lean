import Conjectures.Goldbach.LocalLegendreRunCurveBoxToll

/-! Sum over the moduli before paying for the common divisor of a modulus and the fixed difference. -/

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

theorem multiples (p : 1 ≤ l) (m : r ≤ M) {d : ℕ} (u : 0 < d) :
    ∑ e ∈ Icc l r, (if d ∣ e then d else 0) ≤ M := by
  rw [←sum_filter,sum_const,smul_eq_mul]
  apply le_trans _ (Nat.div_mul_le_self M d)
  apply Nat.mul_le_mul_right
  have e : (Icc 1 (M/d)).card = M/d := by simp
  conv_rhs => rw [←e]
  apply card_le_card_of_injOn (fun b => b/d)
  · intro b i
    obtain ⟨j,k⟩ := mem_filter.mp i
    have t := p.trans (mem_Icc.mp j).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd t k) u,
      Nat.div_le_div_right ((mem_Icc.mp j).2.trans m)⟩
  intro x i y j k
  exact (Nat.div_mul_cancel (mem_filter.mp i).2).symm.trans
    ((congrArg (fun n => n*d) k).trans (Nat.div_mul_cancel (mem_filter.mp j).2))

theorem gcd_sum (p : 1 ≤ l) (m : r ≤ M) (u : 1 ≤ h) :
    ∑ e ∈ Icc l r,e.gcd h ≤ h.divisors.card*M := by
  calc
    _ ≤ ∑ e ∈ Icc l r,∑ d ∈ h.divisors,(if d ∣ e then d else 0) := by
      apply sum_le_sum
      intro e _
      have j : e.gcd h ∈ h.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by omega⟩
      apply le_trans _ (single_le_sum (f := fun d => if d ∣ e then d else 0) (fun _ _ => Nat.zero_le _) j)
      rw [ite_eq_left (Nat.gcd_dvd_left ..)]
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [smul_eq_mul] using
        sum_le_card_nsmul h.divisors (fun d => ∑ e ∈ Icc l r,if d ∣ e then d else 0) M
          (fun _ j => multiples p m (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp j).1 u))

theorem paid_gcd (n : Smooth M s) (x : h ≤ M) (p : 1 ≤ l) (m : r ≤ M) (u : 1 ≤ h) :
    ∑ e ∈ Icc l r,bill M e h s ≤ 10*s^4*Real.sqrt M*(s*M) := by
  unfold bill
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have t := Nat.cast_le (α := ℝ) |>.mpr (gcd_sum p m u)
  rw [Nat.cast_sum,Nat.cast_mul] at t
  exact t.trans (mul_le_mul_of_nonneg_right (n.div h u x) (by positivity))

#print axioms multiples
#print axioms gcd_sum
#print axioms paid_gcd
end LocalLegendre.RunCurveBox
