import Conjectures.Goldbach.LocalLegendreRunCurveBoxPull
import Conjectures.Goldbach.LocalLegendreRunCurveBoxUnit

/-! Separate each common divisor of the first coordinate and the modulus before applying the unit rectangle theorem. -/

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

def part (X : Finset ℕ) (e g : ℕ) := X.filter (fun b => b.gcd e = g)

theorem divided_hit (p : 0 < g) (t : g ∣ e) (w : g ∣ h) (x c : ℕ) :
    hit (e/g) (h/g) x c = hit e h (g*x) c := by
  have r : e/g ∣ x*c+h/g ↔ e ∣ g*x*c+h := by
    rw [← Nat.mul_dvd_mul_iff_left p,Nat.mul_div_cancel' t,mul_add,←mul_assoc,Nat.mul_div_cancel' w]
  unfold hit
  simp only [r]

theorem pull_sum (X : Finset ℕ) (p : 0 < g) (t : g ∣ e) (w : g ∣ h) (c : ℕ) :
    ∑ x ∈ pull g X, localHit (e/g) (h/g) x c = ∑ b ∈ part X e g,hit e h b c := by
  unfold localHit
  rw [←sum_filter]
  apply sum_nbij' (fun x => g*x) (fun b => b/g)
  · intro x i
    obtain ⟨j,k⟩ := mem_filter.mp i
    have y : (g*x).gcd e = g := by
      calc
        _ = (g*x).gcd (g*(e/g)) := by rw [Nat.mul_div_cancel' t]
        _ = _ := by rw [Nat.gcd_mul_left,k.gcd_eq_one,mul_one]
    exact mem_filter.mpr ⟨(mem_pull p).mp j,y⟩
  · intro b i
    obtain ⟨j,k⟩ := mem_filter.mp i
    rw [←k]
    exact mem_filter.mpr ⟨(mem_pull (k.symm ▸ p)).mpr (by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)];exact j),
      Nat.coprime_div_gcd_div_gcd (by omega)⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ p
  · intro b i
    rw [←(mem_filter.mp i).2,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  · exact fun x _ => divided_hit p t w x c

theorem zero_part (X : Finset ℕ) (w : ¬ g ∣ h) (c : ℕ) :
    ∑ b ∈ part X e g,hit e h b c = 0 := by
  apply sum_eq_zero
  intro b i
  have t := (mem_filter.mp i).2
  unfold hit
  apply ite_eq_right
  intro j
  apply w
  rw [←t]
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) c)).mp
    ((Nat.gcd_dvd_right ..).trans j)

#print axioms divided_hit
#print axioms pull_sum
#print axioms zero_part
end LocalLegendre.RunCurveBox
