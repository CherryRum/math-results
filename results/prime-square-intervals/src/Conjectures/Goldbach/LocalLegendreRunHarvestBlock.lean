import Conjectures.Goldbach.LocalLegendreRunLoopExtract
import Conjectures.Goldbach.LocalLegendreRunFifthResult
import Conjectures.Goldbach.LocalLegendreRunShiftGridProducts

/-! One integer sampling scale, with the left endpoint removed before modulation. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunHarvest
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

open RunLoop (Samples Level wave Peaks)
open RunFifth (Crowd Thin Failure missing)
open RunFifth.Pairs (height)
open RunShiftGrid (phase phase_norm add_phase)
variable {N : ℝ} {P : ℕ} {J : Finset ℕ} {a : ℕ → ℂ}

def span (P : ℕ) := (P:ℝ)^(6/5:ℝ)
def amplitude (P : ℕ) := (P:ℝ)^(37/50:ℝ)
def limit (P : ℕ) := (P:ℝ)^(17/25:ℝ)

def sumAt (P : ℕ) (a : ℕ → ℂ) (t : ℝ) :=
  ∑ n ∈ Ioc P (2*P), a n * (n:ℂ)^(-(t:ℂ) * Complex.I)

def Obstruction (P : ℕ) :=
  ∃ (a : ℕ → ℂ) (J : Finset ℕ), (∀ n, ‖a n‖ ≤ 1) ∧
    (∀ j ∈ J, (j:ℝ) ≤ span P) ∧ limit P < J.card ∧
    ∀ j ∈ J, amplitude P ≤ ‖sumAt P a j‖

theorem phase_form (P : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    sumAt P a t = ∑ n ∈ Ioc P (2*P), a n * phase t n := by
  simp only [sumAt, phase, neg_mul]

theorem left (P : ℕ) (a : ℕ → ℂ) (j : ℕ) :
    wave P a j = a P * phase j P + sumAt P a j := by
  have h : Icc P (2*P) = insert P (Ioc P (2*P)) := by
    ext i
    simp only [mem_Icc,mem_insert,mem_Ioc]
    omega
  rw [wave,h,sum_insert (by simp),phase_form]

theorem margin : ∀ᶠ P : ℕ in atTop, 1 + amplitude P ≤ (P:ℝ)^(743/1000:ℝ) := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/1000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually_ge_atTop 2, eventually_ge_atTop (1:ℕ)] with P b p
  change 2 ≤ (P:ℝ)^(3/1000:ℝ) at b
  have x : 1 ≤ (P:ℝ) := by exact_mod_cast p
  have y : 1 ≤ amplitude P := Real.one_le_rpow x (by norm_num)
  calc
    _ ≤ amplitude P * 2 := by linarith
    _ ≤ amplitude P * (P:ℝ)^(3/1000:ℝ) := mul_le_mul_of_nonneg_left b (by linarith)
    _ = _ := by
      unfold amplitude
      rw [← Real.rpow_add (by positivity)]
      norm_num

theorem remove_left (p : 1 ≤ P) (b : 1 + amplitude P ≤ (P:ℝ)^(743/1000:ℝ))
    (h : ∀ n, ‖a n‖ ≤ 1) {j : ℕ} (v : (P:ℝ)^(743/1000:ℝ) ≤ ‖wave P a j‖) :
    amplitude P ≤ ‖sumAt P a j‖ := by
  rw [left] at v
  have r := v.trans (norm_add_le _ _)
  rw [norm_mul,phase_norm p,mul_one] at r
  linarith [h P]

def twist (a : ℕ → ℂ) (u : ℕ) (n : ℕ) := if n = 0 then 0 else a n * phase u n

theorem bounded (h : ∀ n, ‖a n‖ ≤ 1) (u n : ℕ) : ‖twist a u n‖ ≤ 1 := by
  unfold twist
  split
  · simp
  · rw [norm_mul,phase_norm (by omega),mul_one]
    exact h n

theorem shift (P : ℕ) (a : ℕ → ℂ) (u k : ℕ) :
    sumAt P (twist a u) k = sumAt P a ↑(u+k) := by
  rw [phase_form,phase_form,Nat.cast_add]
  refine sum_congr rfl fun n m => ?_
  have p : 1 ≤ n := by have := (mem_Ioc.mp m).1; omega
  rw [twist,ite_eq_right (by omega),mul_assoc,add_phase p]

#print axioms phase_form
#print axioms left
#print axioms margin
#print axioms remove_left
#print axioms bounded
#print axioms shift
end LocalLegendre.RunHarvest
