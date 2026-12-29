import Conjectures.Goldbach.LocalLegendreRunWidePairsDetector
import Conjectures.Goldbach.LocalLegendreLocalityRows

/-! Use the absolute ordinate as cell coordinate, also for reflected samples. Only nonnegative ordinates are needed in the sampling theorem. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.RunWidePairs
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}
open LocalLegendre.RunTandem (Room slack edge)

def width (N : ℝ) := N^(69/100:ℝ)
def height (N : ℝ) := N^(1+1/100000:ℝ)
def step (N : ℝ) := ⌊width N⌋₊+1
def count (N : ℝ) := ⌊height N/step N⌋₊+1
def index (N : ℝ) (z : ℂ) := ⌊|z.im|/step N⌋₊
def cell (N : ℝ) (Z : Finset ℂ) (j : ℕ) := Z.filter fun z => index N z=j

theorem step_pos (N : ℝ) : 0 < (step N:ℝ) := by unfold step; positivity

theorem step_ge (N : ℝ) : width N < step N := by
  simpa [step] using Nat.lt_floor_add_one (width N)

theorem in_cell (N : ℝ) (z : ℂ) :
    edge (step N) (index N z) ≤ |z.im| ∧ |z.im| < edge (step N) (index N z+1) := by
  have p := step_pos N
  unfold edge index
  rw [Nat.cast_add,Nat.cast_one,←le_div_iff₀ p,←div_lt_iff₀ p]
  exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem inside (N : ℝ) {z : ℂ} (i : |z.im| ≤ height N) : index N z ∈ range (count N) :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right i (step_pos N).le)))

theorem room_step (s : Room N) :
    (step N:ℝ) ≤ N^(691/1000:ℝ) ∧ edge (step N) (count N) ≤ N^(1001/1000:ℝ) := by
  have np := zero_lt_one.trans_le s.base
  have p := step_pos N
  have r := Real.one_le_rpow s.base (by norm_num : (0:ℝ) ≤ 69/100)
  have h := s.big
  have l : (step N:ℝ) ≤ N^(691/1000:ℝ) := by
    have a := Nat.floor_le (by positivity : 0 ≤ N^(69/100:ℝ))
    unfold step width
    push_cast
    have x : 2 ≤ N^((691/1000:ℝ)-69/100) := (by linarith only [h] : 2 ≤ slack N).trans
      (Real.rpow_le_rpow_of_exponent_le s.base (by norm_num : (1/10000:ℝ) ≤ 691/1000-69/100))
    have y := mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ N^(69/100:ℝ))
    rw [←Real.rpow_add np,sub_add_cancel] at y
    linarith only [r,a,y]
  refine ⟨l,?_⟩
  have a := (le_div_iff₀ p).mp (Nat.floor_le
    (by unfold height;positivity : 0 ≤ height N/(step N:ℝ)))
  have b : (step N:ℝ) ≤ height N := l.trans (Real.rpow_le_rpow_of_exponent_le s.base
    (by norm_num : (691/1000:ℝ) ≤ 1+1/100000))
  have x : 2 ≤ N^((1001/1000:ℝ)-(1+1/100000)) := (by linarith only [h] : 2 ≤ slack N).trans
    (Real.rpow_le_rpow_of_exponent_le s.base (by norm_num : (1/10000:ℝ) ≤ 1001/1000-(1+1/100000)))
  have y := mul_le_mul_of_nonneg_right x (by unfold height;positivity : 0 ≤ height N)
  unfold height at y
  rw [←Real.rpow_add np,sub_add_cancel] at y
  unfold edge count
  push_cast
  unfold height at a b ⊢
  linarith only [a,b,y]

#print axioms step_pos
#print axioms step_ge
#print axioms in_cell
#print axioms inside
#print axioms room_step
end LocalLegendre.RunWidePairs
