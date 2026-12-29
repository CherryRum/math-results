import Conjectures.Goldbach.LocalLegendreRunFifthPile
import Conjectures.Goldbach.LocalLegendreRunShiftGridTransfer

/-! One polynomial on a grid of integral heights, with a common normalization. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunLoop
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

open RunFifth (Packet Critical Crowd)
open RunFifth.Pairs (height)
open RunFlex.Pairs (slack Room room)
open RunShiftGrid (phase profile sample)
variable {N : ℝ} {T M P : ℕ} {A : ℕ → ℂ} {Z : Finset ℂ} {σ : ℝ} {J : Finset ℕ}

def axis (j : ℕ) : ℂ := (j:ℂ)*Complex.I

def scaled (M : ℕ) (A : ℕ → ℂ) (F : Finset ℕ) (n : ℕ) : ℂ :=
  if n ≤ 2*M then (profile (2*M) F n:ℂ)*A n/4 else 0

theorem coeff (q : Packet N Z T M σ A) (F : Finset ℕ) :
    (∀ n, ‖scaled M A F n‖ ≤ n.divisors.card) ∧ (∀ n, n < M → scaled M A F n = 0) := by
  have lo (n : ℕ) (e : n < M) : scaled M A F n = 0 := by simp [scaled,q.start n e]
  refine ⟨fun n => ?_,lo⟩
  rcases lt_or_ge n M with v|v
  · rw [lo n v,norm_zero]; positivity
  unfold scaled
  split
  · rename_i b
    obtain ⟨l,h⟩ := RunShiftGrid.profile_range q.length v b le_rfl F
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l]
    norm_num
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<4),mul_comm _ (4:ℝ)]
    exact mul_le_mul h (q.bound n) (norm_nonneg _) (by norm_num)
  rw [norm_zero]; positivity

theorem eval_grid (M : ℕ) (A : ℕ → ℂ) (F : Finset ℕ) (j : ℕ) :
    dirichletPoly (scaled M A F) (2*M) (axis j) = sample (2*M) A F j / 4 := by
  unfold dirichletPoly sample
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro n i
  rw [scaled,ite_eq_left (mem_Icc.mp i).2]
  unfold axis phase
  push_cast
  ring

def GridData (N : ℝ) (M : ℕ) (b : ℕ → ℂ) (J : Finset ℕ) : Prop :=
  (∀ n, ‖b n‖ ≤ n.divisors.card) ∧ (∀ n, n < M → b n = 0) ∧
  N^(5925/10000:ℝ) < 2*slack N*J.card ∧
  ∀ j ∈ J, (j:ℝ) ≤ height N ∧
    ((2*M:ℕ):ℝ)^(7435/10000:ℝ) / (slack N)^2 ≤ ‖dirichletPoly b (2*M) (axis j)‖

open private unit_interval_zero_count from AnalyticNumberTheory.PrimeDistribution.HuxleyDensity

theorem integer_samples :
    ∀ᶠ N : ℝ in atTop, ∀ {Z : Finset ℂ} {T M : ℕ} {σ : ℝ} {A : ℕ → ℂ},
    Packet N Z T M σ A → Critical N M σ → N^(5925/10000:ℝ) < Z.card →
    ∃ b J, GridData N M b J := by
  obtain ⟨K,k,u⟩ := unit_interval_zero_count
  filter_upwards [room,RunFifth.Pairs.losses k,RunFifth.Pairs.losses (by norm_num : (0:ℝ)<64)]
    with N s f g Z T M σ A q r big
  have n : 1 ≤ (T:ℝ) := (RunFifth.width_one s.base).trans q.scales.lo
  have t : 1 ≤ T := by exact_mod_cast n
  have p : 1 ≤ 2*M := by have := q.length; omega
  have hp : 1 ≤ ((2*M:ℕ):ℝ) := by exact_mod_cast p
  have nh : (T:ℝ) ≤ height N := q.scales.hi
  have l := Real.log_nonneg n
  have h := u t (by linarith only [r.1] : 1/2 ≤ σ) Z (fun z i => by
    obtain ⟨z₀,a,b,c,d,_⟩ := q.zeros z i
    exact ⟨z₀,a,b,c,d⟩)
  obtain ⟨F,J,size,large⟩ := RunShiftGrid.grid (S:=Z) (u:=0) (W:=height N)
    (σ:=7435/10000) p A (by positivity : 0 ≤ 1/(64*(1+log T)))
    (fun z i => by
      obtain ⟨_,a,b,c,_,d⟩ := q.zeros z i
      exact ⟨abs_le.mpr ⟨by linarith [r.1],b.le⟩,r.1.trans a,by linarith,by simpa using d⟩)
    (fun w => (h w).trans (f n nh)) q.hit
  obtain ⟨x,y⟩ := coeff q F
  refine ⟨scaled M A F,J,x,y,big.trans_le size,fun j i => ⟨(large j i).1,?_⟩⟩
  rw [eval_grid,norm_div]
  have v := (large j i).2
  rw [zero_add] at v
  rw [show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
  have b := g n nh
  have z : 72*(64*(1+log T)) ≤ (slack N)^2 :=
    (mul_le_mul (by linarith only [s.big] : (72:ℝ) ≤ slack N) b (by positivity)
      (by linarith only [s.big])).trans_eq (sq _).symm
  apply le_trans _ (div_le_div_of_nonneg_right v (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_one_div,div_div,div_div,show 64*(1+log T)*(18*4)=72*(64*(1+log T)) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) z

#print axioms coeff
#print axioms eval_grid
#print axioms integer_samples
end LocalLegendre.RunLoop
