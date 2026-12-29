import RunAllStartsTransfer
import RunHarvestInterface
import GuthMaynard.LargeValuesFinal

/-! Prime-free square intervals in fifth-power windows, uniformly in the starting index. -/
noncomputable section
open Filter Finset
open scoped Classical
open RiemannZeta.GuthMaynard
namespace LocalLegendre.RunAllStarts
open RunFifth (missing)

theorem avoid :
    ∀ᶠ P : ℕ in atTop, ¬RunHarvest.Fixed P :=
  RunHarvest.sparse (RunHarvest.interface guthMaynardLargeValues_native)

theorem fifth :
    ∀ᶠ N : ℕ in atTop,
      (((Ico N (N+⌊(N:ℝ)^(1/5:ℝ)⌋₊)).filter fun n =>
        ¬∃ p : ℕ, p.Prime ∧ n^2 < p ∧ p < (n+1)^2).card : ℝ) ≤
        (N:ℝ)^(39973/200000:ℝ) :=
  RunHarvest.short_block avoid

theorem longer :
    ∀ᶠ N : ℕ in atTop, ∀ (K : ℕ) (u : ℝ), 0 ≤ u → u ≤ 27/200000 →
      (N:ℝ)^(39973/200000+u) ≤ K →
      ((missing N K).card : ℝ) ≤ 4*(K:ℝ)/(N:ℝ)^u :=
  RunHarvest.vacancies avoid

theorem first :
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, N ≤ m ∧ m ≤ N+⌊(N:ℝ)^(39973/200000:ℝ)⌋₊ ∧
      ∃ p : ℕ, p.Prime ∧ m^2 < p ∧ p < (m+1)^2 :=
  initial fifth

theorem patterns :
    ∀ᶠ N : ℕ in atTop, ∀ H : Finset ℕ, (∀ d ∈ H, d ≤ N) →
      8 * (H.card:ℝ) ≤ (N:ℝ)^(27/200000:ℝ) →
      ∃ S : Finset ℕ, S ⊆ Ico N (N+⌊(N:ℝ)^(1/5:ℝ)⌋₊) ∧
        ⌊(N:ℝ)^(1/5:ℝ)⌋₊ ≤ 2*S.card ∧
        ∀ x ∈ S, ∀ d ∈ H, ∃ p : ℕ, p.Prime ∧
          (x+d)^2 < p ∧ p < (x+d+1)^2 := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [transfer fifth, eventually_ge_atTop (1:ℕ),
    t.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually_ge_atTop 2)]
    with N g n w H r h
  obtain ⟨S,a,b,c⟩ := g H r
  exact ⟨S,a,many n w h b,c⟩

#print axioms avoid
#print axioms fifth
#print axioms longer
#print axioms first
#print axioms patterns
end LocalLegendre.RunAllStarts
