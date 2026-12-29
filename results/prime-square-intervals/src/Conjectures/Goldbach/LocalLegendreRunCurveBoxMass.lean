import Conjectures.Goldbach.LocalLegendreRunCurveBoxDivide

/-! A density applicable on the entire vertical axis for each short horizontal segment. -/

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

def portion (e h g : ℕ) (X : Finset ℕ) :=
  if g ∣ h then density (e/g) (pull g X) else 0

def mass (e h : ℕ) (X : Finset ℕ) := ∑ g ∈ e.divisors,portion e h g X

theorem mass_nn (e h : ℕ) (X : Finset ℕ) : 0 ≤ mass e h X := by
  apply sum_nonneg
  intro g _
  unfold portion density
  split <;> positivity

theorem portion_bound (p : 0 < e) (u : g ∣ e) (f : segment X) (m : X.card ≤ B)
    (t : 1 ≤ h) (a : h ≤ B) :
    portion e h g X ≤ 2*B/(e:ℝ) := by
  unfold portion
  split
  next j =>
    have gp := Nat.pos_of_dvd_of_pos u p
    have b : 1 ≤ e/g := Nat.div_pos (Nat.le_of_dvd p u) gp
    have k := pull_size gp f
    have w := Nat.le_of_dvd t j
    have z : (pull g X).card*g ≤ 2*B := by omega
    have eq : (e:ℝ) = ((e/g:ℕ):ℝ)*g := by exact_mod_cast (Nat.div_mul_cancel u).symm
    unfold density
    rw [div_le_div_iff₀ (by exact_mod_cast b : (0:ℝ)< (e/g:ℕ)) (by exact_mod_cast p : (0:ℝ)< e)]
    rw [eq, mul_comm ((e/g:ℕ):ℝ),←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast ((Nat.mul_le_mul_right g (card_le_card (filter_subset _ (pull g X)))).trans z)
  positivity

theorem mass_bound (p : 0 < l) (u : l ≤ e) (f : segment X) (m : X.card ≤ B)
    (t : 1 ≤ h) (a : h ≤ B) (x : (e.divisors.card:ℝ) ≤ s) :
    mass e h X ≤ 2*s*B/l := by
  have b := p.trans_le u
  have j := sum_le_card_nsmul e.divisors (fun g => portion e h g X) (2*B/(e:ℝ))
    (fun _ v => portion_bound b (Nat.mem_divisors.mp v).1 f m t a)
  rw [nsmul_eq_mul] at j
  apply j.trans
  have z := (Nat.cast_nonneg _).trans x
  apply (mul_le_mul x (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 2*B)
    (by exact_mod_cast p : (0:ℝ) < l) (Nat.cast_le.mpr u)) (by positivity) z).trans
  exact le_of_eq (by ring)

#print axioms mass_nn
#print axioms portion_bound
#print axioms mass_bound
end LocalLegendre.RunCurveBox
