import Conjectures.Goldbach.LocalLegendreAmplifyUniform
import Conjectures.Goldbach.LocalLegendreHybridRows

/-! A power-saving count of bad square rows for *open* real intervals.
The primes lie in the left half, so neither endpoint is counted. -/

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Amplify
set_option maxHeartbeats 900000
open Real

open LocalLegendre.Spectral

def abundant (N i : ℕ) (e : ℝ) :=
  ∀ x y : ℝ, Spectral.edge N i ≤ x → y ≤ Spectral.edge N (i+1) → floorLength N e ≤ y-x →
    ∃ S : Finset ℕ, (y-x)/(16*log N) ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)<y

theorem good_abundant {e : ℝ} (he : 0<e) (he' : e ≤ 1/10000) :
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
  have xp : 0<x := lt_of_lt_of_le (by unfold Spectral.edge; positivity) hx
  apply Hybrid.many_inside hn xp xy (hy.trans (edge_range hi).2)
  have g := h i hi ok x ((x+y)/2) hx (by linarith) (by linarith)
  rw [pow_one,discrepancy] at g
  have a := (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans g
  linarith only [a,len,neg_le_abs
    (Chebyshev.theta ((x+y)/2)-Chebyshev.theta x-((x+y)/2-x))]

theorem abundant_bound {e : ℝ} (he : 0<e) (he' : e ≤ 1/10000) :
    ∀ᶠ N : ℕ in atTop, (((range N).filter fun i => ¬abundant N i e).card:ℝ) ≤
      (N:ℝ)^(loss e) := by
  filter_upwards [few_expensive he he' 1,good_abundant he he'] with N h g
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨m,b⟩ := mem_filter.mp hi
  exact of_not_not (fun ok => b (g i (mem_range.mp m) ok))

theorem gap_by_parameter {e : ℝ} (he : 0 < e) (hu : e ≤ 1/10000) :
    ∀ᶠ N : ℕ in atTop, (((range N).filter fun i => emptyRow (N+i)).card:ℝ) ≤
      (N:ℝ)^(loss e) := by
  filter_upwards [abundant_bound he hu,
    eventually_gt_atTop (1:ℕ)] with N h hn
  have nr : 1<(N:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans nr
  have lp := Real.log_pos nr
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨m,b⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨m,?_⟩
  intro good
  have u : floorLength N e ≤ N :=
    div_le_self np.le (Real.one_le_rpow nr.le (by positivity))
  have len : (N:ℝ)≤Spectral.edge N (i+1)-Spectral.edge N i := by
    unfold Spectral.edge
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  obtain ⟨S,s,c⟩ := good _ _ le_rfl le_rfl (u.trans len)
  have ps : 0<(S.card:ℝ) := lt_of_lt_of_le (div_pos (np.trans_le len) (by positivity)) s
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<S.card by exact_mod_cast ps)
  obtain ⟨a,l,r⟩ := c p hp
  apply b
  unfold Spectral.edge at l r
  refine ⟨p,a,by exact_mod_cast l,?_⟩
  rw [Nat.cast_add,Nat.cast_one,←add_assoc] at r
  exact_mod_cast r

/-- One exceptional set for every real subinterval in each row. -/
theorem all_subintervals {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/20000) :
    ∀ᶠ N : ℕ in atTop,
      (((range N).filter fun i => ¬∀ x y : ℝ, Spectral.edge N i ≤ x → y ≤ Spectral.edge N (i+1) →
        (N:ℝ)^(1-η) ≤ y-x →
          ∃ S : Finset ℕ, (y-x)/(16*log N) ≤ S.card ∧
            ∀ p ∈ S, p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)<y).card:ℝ) ≤ (N:ℝ)^(2/3+51*η) := by
  filter_upwards [abundant_bound (e:=2*η) (by positivity) (by linarith),
    eventually_gt_atTop (0:ℕ)] with N h hn
  have np : 0<(N:ℝ) := by exact_mod_cast hn
  have eq : floorLength N (2*η) = (N:ℝ)^(1-η) := by
    rw [floorLength,show 2*η/2=η by ring,Real.rpow_sub np,Real.rpow_one]
  unfold abundant at h
  rw [eq,show loss (2*η)=2/3+51*η by unfold loss; ring] at h
  exact h

/-- For each fixed positive epsilon and every sufficiently large N,
count the offsets i < N with no prime strictly between the consecutive squares. -/
theorem square_gap_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (((range N).filter fun i => emptyRow (N+i)).card:ℝ) ≤
      (N:ℝ)^(2/3+ε) := by
  let e := min (1/10000:ℝ) (2*ε/51)
  have he : 0 < e := by unfold e; positivity
  have hu : e ≤ 1/10000 := min_le_left ..
  have hl : loss e ≤ 2/3+ε := by
    unfold loss
    linarith [show e ≤ 2*ε/51 from min_le_right ..]
  filter_upwards [gap_by_parameter he hu,eventually_ge_atTop (1:ℕ)] with N h hn
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hl)

#print axioms abundant_bound
#print axioms all_subintervals
#print axioms square_gap_bound
end LocalLegendre.Amplify
