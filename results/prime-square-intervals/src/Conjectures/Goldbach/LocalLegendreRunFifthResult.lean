import Conjectures.Goldbach.LocalLegendreRunFifthUniform
import Conjectures.Goldbach.LocalLegendreRunFifthDensity
import Conjectures.Goldbach.LocalLegendreRunFifthClose

/-! Prime counts and a necessary spectral obstruction. Any use of a density input is explicit. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

open Pairs (step height)

def missing (N K : ℕ) :=
  (Ico N (N+K)).filter fun n => ¬∃ p : ℕ,p.Prime ∧ n^2 < p ∧ p < (n+1)^2

def Failure (N : ℕ) : Prop :=
  (N:ℝ)^(39973/200000:ℝ) < (missing N ⌊(N:ℝ)^(1/5:ℝ)⌋₊).card

theorem force :
    ∀ᶠ N : ℕ in atTop, Failure N → Crowd N := by
  filter_upwards [empty_block] with N h b
  by_contra g
  have u := h g
  rw [numerical] at u
  apply (not_le.mpr b)
  apply le_trans _ u
  apply Nat.cast_le.mpr
  apply le_trans _ (from_index (P:=Spectral.emptyRow) (N:=N) (fun i hi e => mem_filter.mpr ⟨mem_range.mpr hi,e⟩))
  apply card_le_card
  intro n i
  exact mem_filter.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp i).2⟩

theorem obstruction :
    ∀ᶠ N : ℕ in atTop, Failure N →
      ∃ (Z : Finset ℂ) (T M : ℕ) (σ : ℝ) (A : ℕ → ℂ),
        Packet N Z T M σ A ∧ Critical N M σ ∧
        (N:ℝ)^(961/1000:ℝ) < T ∧ (N:ℝ)^(5925/10000:ℝ) < Z.card ∧
        packed N Z ∧ (N:ℝ)^(1795/10000:ℝ) < (occupied N Z).card ∧
        ∀ L : ℕ, 1 ≤ L → (L:ℝ) ≤ (N:ℝ)^(38/100:ℝ) →
          (N:ℝ)^(9735/10000:ℝ) < 2*L*closePairs Z ((step N:ℝ)/L) := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [force,t.eventually high,t.eventually
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).eventually_ge_atTop 2)]
    with N g h c b
  obtain ⟨Z,T,M,σ,A,q,r,s,d⟩ := g b
  exact ⟨Z,T,M,σ,A,q,r,h q r s,s,d,many_cells q d s,many_pairs q d s c⟩

theorem census_obstruction :
    ∀ᶠ N : ℕ in atTop, Failure N → (N:ℝ)^(5925/10000:ℝ) < total (height N) := by
  filter_upwards [force] with N g b using total_large (g b)

theorem short_block {b : ℝ} (r : b ≤ easierRate) (input : DensityAt b) :
    ∀ᶠ N : ℕ in atTop, ((missing N ⌊(N:ℝ)^(1/5:ℝ)⌋₊).card:ℝ) ≤ (N:ℝ)^(39973/200000:ℝ) := by
  filter_upwards [force,eventually_thin r input] with N f h using le_of_not_gt fun i => h (f i)

theorem from_GM (input : DensityAt gmRate) :
    ∀ᶠ N : ℕ in atTop, ((missing N ⌊(N:ℝ)^(1/5:ℝ)⌋₊).card:ℝ) ≤ (N:ℝ)^(39973/200000:ℝ) :=
  short_block published_rate.le input

theorem density {u ε b : ℝ} (r : b ≤ easierRate) (assumptionAtLine : DensityAt b) (p : 0 < u) (q : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, (N:ℝ)^(39973/200000+u) ≤ K →
      ((missing N K).card:ℝ) ≤ ε*K := by
  let t := min u (27/200000)
  have x : 0 < t := lt_min p (by norm_num)
  have h := (tendsto_rpow_atTop x).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [vacancies (eventually_thin r assumptionAtLine),h.eventually_ge_atTop (4/ε),eventually_ge_atTop (1:ℕ)]
    with N g b n K k
  change 4/ε ≤ (N:ℝ)^t at b
  have a : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have np := zero_lt_one.trans_le a
  have l := (Real.rpow_le_rpow_of_exponent_le a
    (add_le_add_right (show t ≤ u from min_le_left ..) (39973/200000:ℝ))).trans k
  apply (g K t x.le (min_le_right ..) l).trans
  rw [div_le_iff₀ (by positivity),mul_right_comm ε]
  exact mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using (div_le_iff₀ q).mp b)
    (Nat.cast_nonneg _)
#print axioms force
#print axioms obstruction
#print axioms census_obstruction
#print axioms short_block
#print axioms from_GM
#print axioms density
end LocalLegendre.RunFifth
