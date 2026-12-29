import Conjectures.Goldbach.LocalLegendreRunShiftGridPush

/-! Translate a finite family of nearby integral frequencies before using the mean square estimate. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunShiftGrid
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

open Complex (I)
variable {ι : Type*} {L P : ℕ} {δ : ℝ}

def speed (j L : ℕ) : ℂ := ((j:ℂ)/L)*I
def drag (p q L : ℕ) : ℂ := ((L:ℝ)*(log q-log p):ℝ)

theorem speed_bound {j : ℕ} (u : j ∈ range L) : ‖speed j L‖ ≤ 2 := by
  have d := mem_range.mp u
  unfold speed
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_I,mul_one]
  exact (div_le_one (by exact_mod_cast (show 0 < L by omega) : (0:ℝ)<L)).mpr
    (by exact_mod_cast d.le) |>.trans (by norm_num)

theorem restore {p q : ℕ} (a : 1 ≤ p) (b : 1 ≤ q) (l : 1 ≤ L) (j : ℕ) :
    phase j q * Complex.exp (drag p q L*speed j L) = phase j p := by
  have g : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have h : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have t : (L:ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  unfold phase drag speed
  rw [Complex.cpow_def_of_ne_zero g, Complex.cpow_def_of_ne_zero h,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_log (Nat.cast_nonneg p),
    Complex.ofReal_log (Nat.cast_nonneg q),←Complex.exp_add]
  simp only [Complex.ofReal_natCast]
  congr 1
  field_simp
  ring

theorem move_mean (F : Finset ι) (p q : ι → ℕ) (b : ι → ℂ) (l : 1 ≤ L) (t : 1 ≤ P)
    (s : ∀ i ∈ F,1 ≤ p i ∧ q i ∈ Icc 1 P) (z : 0 ≤ δ) (v : δ ≤ 1/2)
    (u : ∀ i ∈ F,‖drag (p i) (q i) L‖ ≤ δ) (w : ∀ i ∈ F, ‖b i‖ ≤ 1) :
    ∑ j ∈ range L, ‖∑ i ∈ F,b i * phase j (p i)‖^2 ≤
      1296 * tax L P * energy F q b P δ := by
  let x := fun i => drag (p i) (q i) L
  obtain ⟨A,g⟩ := recover F (range L) (fun j i => b i * phase j (q i)) x
    (fun j => speed j L) (fun _ a => speed_bound a)
  have r (j : ℕ) : ∑ i ∈ F,b i * phase j (p i) =
      ∑ i ∈ F,b i * phase j (q i) * Complex.exp (x i * speed j L) := by
    apply sum_congr rfl
    intro i m
    rw [mul_assoc,restore (s i m).1 (mem_Icc.mp (s i m).2).1 l]
  simp_rw [r]
  apply g.trans
  apply (mul_le_mul_of_nonneg_left (move_cost (L := L) F q b x A t
    (fun i h => (s i h).2) z v u w) (by norm_num : (0:ℝ) ≤ 648)).trans
  exact le_of_eq (by ring)

#print axioms speed_bound
#print axioms restore
#print axioms move_mean
end LocalLegendre.RunShiftGrid
