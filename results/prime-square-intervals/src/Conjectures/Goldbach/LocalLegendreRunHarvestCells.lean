import Conjectures.Goldbach.LocalLegendreRunHarvestBlock

/-! A long set of peaks forces one translated cell to contain many peaks. -/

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

def width (P : ℕ) := ⌊span P⌋₊ + 1
def bins (N : ℝ) (P : ℕ) := range (⌊height N / span P⌋₊ + 1)

theorem label (p : 1 ≤ P) (s : Samples N P J) (j : ℕ) (m : j ∈ J) :
    j / width P ∈ bins N P := by
  have b : span P ≤ (width P:ℝ) := by
    simp only [width,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have t : 0 < span P := by unfold span; positivity
  rw [bins,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (by
    have x : 0 ≤ height N := (Nat.cast_nonneg _).trans (s.domain j m)
    exact div_nonneg x t.le), le_div_iff₀ t]
  apply le_trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))
  apply le_trans _ (s.domain j m)
  exact_mod_cast Nat.div_mul_le_self j (width P)

theorem rich (p : 1 ≤ P) (s : Samples N P J)
    (z : ((bins N P).card:ℝ) * limit P < J.card) :
    ∃ d : ℕ, limit P < (J.filter fun j => j / width P = d).card := by
  by_contra! u
  have r := card_eq_sum_card_fiberwise (f:=fun j => j / width P) (t:=bins N P) (s:=J)
    (fun j m => label p s j m)
  have h := sum_le_sum (s:=bins N P) fun d _ => u d
  rw [sum_const,nsmul_eq_mul] at h
  rw [r,Nat.cast_sum] at z
  exact (not_le.mpr z) h

theorem split_index (P j d : ℕ) (e : j / width P = d) :
    width P * d + j % width P = j := by
  rw [← e, Nat.div_add_mod]

theorem rebase (h : ∀ n, ‖a n‖ ≤ 1)
    (g : ∀ j ∈ J, amplitude P ≤ ‖sumAt P a j‖)
    (d : ℕ) (r : limit P < (J.filter fun j => j / width P = d).card) :
    Obstruction P := by
  let X := J.filter fun j => j / width P = d
  let k := fun j : ℕ => j % width P
  have inj : Set.InjOn k X := by
    intro i u j v e
    exact (split_index P i d (mem_filter.mp u).2).symm.trans
      ((congrArg (width P * d + ·) e).trans (split_index P j d (mem_filter.mp v).2))
  refine ⟨twist a (width P * d),X.image k,bounded h _,?_,?_,?_⟩
  · intro j m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ
      (Nat.mod_lt i (show 0 < width P from Nat.succ_pos _)))).trans (Nat.floor_le
        (by unfold span; positivity))
  · rw [card_image_of_injOn inj]
    exact r
  · intro j m
    obtain ⟨i,t,rfl⟩ := mem_image.mp m
    rw [shift,show width P * d + k i = i from split_index P i d (mem_filter.mp t).2]
    exact g i (mem_filter.mp t).1

#print axioms label
#print axioms rich
#print axioms split_index
#print axioms rebase
end LocalLegendre.RunHarvest
