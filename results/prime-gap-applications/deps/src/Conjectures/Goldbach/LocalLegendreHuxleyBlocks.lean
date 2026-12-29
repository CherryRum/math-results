import Conjectures.Goldbach.LocalLegendreBlockDensity
import AnalyticNumberTheory.PrimeDistribution.HuxleyPrimeIntervals

/-! Unconditional square-block bounds, including the centered character moment
for any admissible geometrical test on each separate row. -/
noncomputable section
open Finset Real Filter Classical
namespace LocalLegendre.BlockTrace
open AnalyticNumberTheory.PrimeDistribution

theorem rich_rows {α t ρ : ℝ} (ha : 1/6<α) (ha' : α<1) (ht : t≤1) (hr : 0≤ρ)
    (gap : (4-t)*ρ<1-t) :
    ∀ᶠ N : ℕ in atTop, ρ*width α N≤(((range (width α N)).filter (fun i => t≤weight N i)).card:ℝ) :=
  block_proportion_of_pnt (by linarith) ha' hr gap
    (huxley_primePi_shortInterval (by linarith) (by linarith)) ht

def traceRows (N K : ℕ) (t : ℝ) := (range K).filter (fun i =>
  ∀ (Q : ℕ) (z D : ℝ), 3<z → z≤((N+i:ℕ):ℝ)^2+1 →
    36*t*N≤(deficit (N+i) Q z D:ℝ)*log N)

theorem rich_traces {α t ρ : ℝ} (ha : 1/6<α) (ha' : α<1) (ht : t≤1) (hr : 0≤ρ)
    (gap : (4-t)*ρ<1-t) :
    ∀ᶠ N : ℕ in atTop, ρ*width α N≤((traceRows N (width α N) t).card:ℝ) := by
  filter_upwards [rich_rows ha ha' ht hr gap,eventually_ge_atTop (2:ℕ)] with N many hn
  apply many.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨iK,score⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨iK,?_⟩
  intro Q z D hz upper
  rw [deficit_eq (by omega) hz upper]
  push_cast
  have Np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have raw := (le_div_iff₀ Np).mp score
  linarith only [raw]

/-- At least one eighth of the rows achieve half the natural prime-count scale.
The block length is the ceiling of one half of the fifth root of its starting row. -/
theorem fifth_root_blocks : ∀ᶠ N : ℕ in atTop,
    let K := width (1/5) N
    (K:ℝ)/8≤(((range K).filter (fun i => (N:ℝ)/(2*log N)≤rowPrimes (N+i))).card:ℝ) := by
  filter_upwards [rich_rows (α:=1/5) (t:=1/2) (ρ:=1/8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num),eventually_ge_atTop (2:ℕ)] with N many hn
  intro K
  have same : ((range K).filter (fun i => 1/2≤weight N i)) =
      (range K).filter (fun i => (N:ℝ)/(2*log N)≤rowPrimes (N+i)) := by
    apply filter_congr
    intro i _
    have N1 : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
    have lp := log_pos N1
    rw [weight,le_div_iff₀ (zero_lt_one.trans N1),div_le_iff₀ (by positivity)]
    constructor <;> intro le <;> linarith only [le]
  change 1/8*(K:ℝ)≤_ at many
  rw [same] at many
  linarith only [many]

#print axioms rich_rows
#print axioms rich_traces
#print axioms fifth_root_blocks
end LocalLegendre.BlockTrace
