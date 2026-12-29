import Conjectures.Goldbach.LocalLegendreHybridUniform
import Conjectures.Goldbach.LocalLegendreSpectralContrast

/-! A power-saving count of bad square rows for *open* real intervals.
The primes lie in the left half, so neither endpoint is counted. -/

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Hybrid
set_option maxHeartbeats 900000
open Real

open LocalLegendre.Spectral

open private intervalPrimeSet intervalPrimeSet_mem intervalPrimeSet_formulas
  from AnalyticNumberTheory.PrimeDistribution.ShortIntervalPrimeCounts

theorem many_inside {N : ℕ} (hn : 2≤(N:ℝ)) {x y : ℝ} (xp : 0<x) (xy : x<y)
    (hy : y≤4*(N:ℝ)^2)
    (inc : (y-x)/4 ≤ Chebyshev.theta ((x+y)/2)-Chebyshev.theta x) :
    ∃ S : Finset ℕ, (y-x)/(16*log N) ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)<y := by
  let z := (x+y)/2
  have xz : x≤z := by unfold z; linarith
  have zy : z<y := by unfold z; linarith
  have np : 0<(N:ℝ) := by linarith
  have lp := Real.log_pos (by linarith : 1<(N:ℝ))
  refine ⟨intervalPrimeSet x z,?_,?_⟩
  · rw [←(intervalPrimeSet_formulas xz).2,div_le_iff₀ (by positivity)]
    have up : log z ≤ 4*log N := by
      have a := Real.log_le_log (xp.trans_le xz) (zy.le.trans hy)
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_mul (by norm_num) (by positivity),
        Real.log_pow,Real.log_pow] at a
      push_cast at a
      linarith [Real.log_le_log (by norm_num) hn]
    have b := (theta_interval_primePi_comparison xp xz).2.trans
      (mul_le_mul_of_nonneg_left up (sub_nonneg.mpr (primePi_mono xz)))
    linarith only [inc.trans b]
  · intro p hp
    obtain ⟨a,b,c⟩ := intervalPrimeSet_mem xp.le xz hp
    exact ⟨a,b,c.trans_lt zy⟩

def abundant (N i : ℕ) (e : ℝ) :=
  ∀ x y : ℝ, edge N i ≤ x → y ≤ edge N (i+1) → floorLength N e ≤ y-x →
    ∃ S : Finset ℕ, (y-x)/(16*log N) ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)<y

theorem good_abundant {e : ℝ} (he : 0<e) (he' : e ≤ 1/2000) :
    ∀ᶠ N : ℕ in atTop, ∀ i < N, i ∉ expensive N e 1 → abundant N i e := by
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [local_bounds he he' 1,gn.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp gn).eventually_ge_atTop 16] with N h hn hl
  change 2≤(N:ℝ) at hn
  change 16≤log N at hl
  have np : 0<(N:ℝ) := by linarith
  have fp : 0<floorLength N e := by unfold floorLength; positivity
  intro i hi ok x y hx hy len
  have xy := sub_pos.mp (fp.trans_le len)
  have xp : 0<x := lt_of_lt_of_le (by unfold edge; positivity) hx
  apply many_inside hn xp xy (hy.trans (edge_range hi).2)
  have g := h i hi ok x ((x+y)/2) hx (by linarith) (by linarith)
  rw [pow_one,discrepancy] at g
  have a := (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans g
  linarith only [a,len,neg_le_abs
    (Chebyshev.theta ((x+y)/2)-Chebyshev.theta x-((x+y)/2-x))]

theorem abundant_bound {e : ℝ} (he : 0<e) (he' : e ≤ 1/2000) :
    ∀ᶠ N : ℕ in atTop, (((range N).filter fun i => ¬abundant N i e).card:ℝ) ≤
      (N:ℝ)^(loss e) := by
  filter_upwards [few_expensive he he' 1,good_abundant he he'] with N h g
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨m,b⟩ := mem_filter.mp hi
  exact of_not_not (fun ok => b (g i (mem_range.mp m) ok))

theorem square_gap_bound :
    ∀ᶠ N : ℕ in atTop, (((range N).filter fun i => emptyRow (N+i)).card:ℝ) ≤
      (N:ℝ)^(79/100:ℝ) := by
  filter_upwards [abundant_bound (e:=1/27500) (by norm_num) (by norm_num),
    eventually_gt_atTop (1:ℕ)] with N h hn
  have nr : 1<(N:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans nr
  have lp := Real.log_pos nr
  rw [show loss (1/27500)=79/100 by unfold loss; norm_num] at h
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨m,b⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨m,?_⟩
  intro good
  have u : floorLength N (1/27500) ≤ N :=
    div_le_self np.le (Real.one_le_rpow nr.le (by norm_num))
  have len : (N:ℝ)≤edge N (i+1)-edge N i := by
    unfold edge
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  obtain ⟨S,s,c⟩ := good _ _ le_rfl le_rfl (u.trans len)
  have ps : 0<(S.card:ℝ) := lt_of_lt_of_le (div_pos (np.trans_le len) (by positivity)) s
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<S.card by exact_mod_cast ps)
  obtain ⟨a,l,r⟩ := c p hp
  apply b
  unfold edge at l r
  refine ⟨p,a,by exact_mod_cast l,?_⟩
  rw [Nat.cast_add,Nat.cast_one,←add_assoc] at r
  exact_mod_cast r

theorem explicit_rows :
    ∀ᶠ N : ℕ in atTop,
      (((range N).filter fun i => ¬∀ x y : ℝ, edge N i ≤ x → y ≤ edge N (i+1) →
        (N:ℝ)^(54999/55000:ℝ) ≤ y-x →
          ∃ S : Finset ℕ, (y-x)/(16*log N) ≤ S.card ∧
            ∀ p ∈ S, p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)<y).card:ℝ) ≤ (N:ℝ)^(79/100:ℝ) := by
  filter_upwards [abundant_bound (e:=1/27500) (by norm_num) (by norm_num),
    eventually_gt_atTop (0:ℕ)] with N h hn
  have np : 0<(N:ℝ) := by exact_mod_cast hn
  have eq : floorLength N (1/27500) = (N:ℝ)^(54999/55000:ℝ) := by
    rw [floorLength,show (54999/55000:ℝ)=1-1/27500/2 by norm_num,Real.rpow_sub np,Real.rpow_one]
  unfold abundant at h
  rw [eq,show loss (1/27500)=79/100 by unfold loss; norm_num] at h
  exact h

#print axioms abundant_bound
#print axioms explicit_rows
#print axioms square_gap_bound
end LocalLegendre.Hybrid
