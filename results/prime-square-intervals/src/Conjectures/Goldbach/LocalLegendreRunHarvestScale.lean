import Conjectures.Goldbach.LocalLegendreRunHarvestCells

/-! Counting the cells and absorbing the factor from the last incomplete cell. -/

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

theorem within (n : 1 ≤ N) (s : Level N P) : span P ≤ height N := by
  have np := zero_lt_one.trans_le n
  refine (Real.rpow_le_rpow (Nat.cast_nonneg P) s.2 (by norm_num : (0:ℝ) ≤ 6/5)).trans ?_
  rw [← Real.rpow_mul np.le]
  exact Real.rpow_le_rpow_of_exponent_le n (by norm_num)

theorem count (n : 1 ≤ N) (s : Level N P) :
    ((bins N P).card:ℝ) ≤ 2 * (height N / span P) := by
  have p : 0 < (P:ℝ) := zero_lt_one.trans_le (RunLoop.base n s)
  have q : 0 < span P := by unfold span; positivity
  have u := (one_le_div q).mpr (within n s)
  rw [bins,card_range,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (zero_le_one.trans u)]

theorem price (n : 1 ≤ N) (s : Level N P) :
    ((bins N P).card:ℝ) * limit P ≤ 2 * N^(292967/500000:ℝ) := by
  have np := zero_lt_one.trans_le n
  have p : 0 < (P:ℝ) := zero_lt_one.trans_le (RunLoop.base n s)
  have l := Real.rpow_le_rpow_of_nonpos (by positivity) s.1 (by norm_num : (-13/25:ℝ) ≤ 0)
  calc
    _ ≤ 2 * (height N / span P) * limit P :=
      mul_le_mul_of_nonneg_right (count n s) (by unfold limit; positivity)
    _ = 2 * height N * (P:ℝ)^(-13/25:ℝ) := by
      rw [span,limit,div_eq_mul_inv,← Real.rpow_neg (by positivity)]
      rw [mul_assoc 2,mul_assoc,← Real.rpow_add p,← mul_assoc]
      norm_num
    _ ≤ 2 * height N * (N^(7963/10000:ℝ))^(-13/25:ℝ) :=
      mul_le_mul_of_nonneg_left l (by unfold height; positivity)
    _ = _ := by
      rw [height,← Real.rpow_mul np.le,mul_assoc,← Real.rpow_add np]
      norm_num

theorem room : ∀ᶠ N : ℝ in atTop, 2 * N^(292967/500000:ℝ) < N^(592/1000:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3033/500000)).eventually_gt_atTop 2] with N n b
  apply (mul_lt_mul_of_pos_right b (show 0 < N^(292967/500000:ℝ) by positivity)).trans_eq
  rw [← Real.rpow_add n]
  norm_num

theorem uniform {Q : ℕ → Prop} (q : ∀ᶠ P : ℕ in atTop, Q P) :
    ∀ᶠ N : ℝ in atTop, ∀ P : ℕ, Level N P → Q P := by
  obtain ⟨L,h⟩ := eventually_atTop.1 q
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<7963/10000)).eventually_ge_atTop L]
    with N n P s using h P (Nat.cast_le.mp (n.trans s.1))

theorem localize : ∀ᶠ N : ℝ in atTop, Peaks N → ∃ P, Level N P ∧ Obstruction P := by
  filter_upwards [eventually_ge_atTop (1:ℝ),uniform margin,room] with N n t y h
  obtain ⟨P,J,a,s,g,b⟩ := h
  have p : 1 ≤ P := by exact_mod_cast RunLoop.base n s.scale
  obtain ⟨d,z⟩ := rich p s (((price n s.scale).trans_lt y).trans_le s.lower)
  exact ⟨P,s.scale,rebase g (fun j m => remove_left p (t P s.scale) g (b j m)) d z⟩

#print axioms within
#print axioms count
#print axioms price
#print axioms room
#print axioms uniform
#print axioms localize
end LocalLegendre.RunHarvest
