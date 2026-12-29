import Conjectures.Goldbach.LocalLegendreRunHarvestScale
import Conjectures.Goldbach.LocalLegendreRunHarvestSamples

/-! A necessary condition at one fixed height, and two explicit sufficient hypotheses. -/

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

def size (P : ℕ) := ⌊limit P⌋₊ + 1

def Fixed (P : ℕ) :=
  ∃ (a : ℕ → ℂ) (J : Finset ℕ), (∀ n, ‖a n‖ ≤ 1) ∧
    (∀ j ∈ J, (j:ℝ) ≤ span P) ∧ J.card = size P ∧
    ∀ j ∈ J, amplitude P ≤ ‖sumAt P a j‖

theorem size_gt (P : ℕ) : limit P < (size P:ℝ) := by
  rw [size,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem trim (P : ℕ) : Obstruction P ↔ Fixed P := by
  constructor
  · rintro ⟨a,J,u,d,r,w⟩
    have y : size P ≤ J.card := Nat.succ_le_of_lt (Nat.floor_lt (by
      unfold limit; positivity) |>.mpr r)
    obtain ⟨W,i,m⟩ := exists_subset_card_eq y
    exact ⟨a,W,u,fun j v => d j (i v),m,fun j v => w j (i v)⟩
  · rintro ⟨a,J,u,d,r,w⟩
    exact ⟨a,J,u,d,by rw [r]; exact size_gt _,w⟩

theorem forced : ∀ᶠ N : ℝ in atTop, Crowd N → ∃ P, Level N P ∧ Fixed P := by
  filter_upwards [RunLoop.extract,localize] with N h g f
  obtain ⟨P,s,r⟩ := g (h f)
  exact ⟨P,s,(trim P).mp r⟩

theorem obstruction : ∀ᶠ N : ℕ in atTop, Failure N → ∃ P, Level N P ∧ Fixed P := by
  filter_upwards [RunFifth.force,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually forced]
    with N f g b using g (f b)

theorem escape (h : ∀ᶠ P : ℕ in atTop, ¬Fixed P) :
    ∀ᶠ N : ℕ in atTop, Thin N := by
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually forced,t.eventually (uniform h)] with N f g r
  obtain ⟨P,s,k⟩ := f r
  exact g P s k

theorem short_block (h : ∀ᶠ P : ℕ in atTop, ¬Fixed P) :
    ∀ᶠ N : ℕ in atTop, ((missing N ⌊(N:ℝ)^(1/5:ℝ)⌋₊).card:ℝ) ≤ (N:ℝ)^(39973/200000:ℝ) := by
  filter_upwards [RunFifth.force,escape h] with N f g using le_of_not_gt fun r => g (f r)

theorem vacancies (h : ∀ᶠ P : ℕ in atTop, ¬Fixed P) :
    ∀ᶠ N : ℕ in atTop, ∀ (K : ℕ) (u : ℝ), 0 ≤ u → u ≤ 27/200000 →
      (N:ℝ)^(39973/200000+u) ≤ K →
      ((missing N K).card:ℝ) ≤ 4*(K:ℝ)/(N:ℝ)^u :=
  RunFifth.vacancies (escape h)

theorem sparse (h : Estimate) : ∀ᶠ P : ℕ in atTop, ¬Fixed P := by
  filter_upwards [samples h] with P b c using b ((trim P).mpr c)

theorem from_estimate (h : Estimate) :
    ∀ᶠ N : ℕ in atTop, ((missing N ⌊(N:ℝ)^(1/5:ℝ)⌋₊).card:ℝ) ≤ (N:ℝ)^(39973/200000:ℝ) :=
  short_block (sparse h)

#print axioms size_gt
#print axioms trim
#print axioms forced
#print axioms obstruction
#print axioms escape
#print axioms short_block
#print axioms vacancies
#print axioms sparse
#print axioms from_estimate
end LocalLegendre.RunHarvest
