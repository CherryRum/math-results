import Conjectures.Goldbach.LocalLegendreAmplifyCost

/-! Keep the actual tested length in the pointwise budget. A single
exceptional set controls every subinterval and every finite packing. -/

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Amplify
set_option maxHeartbeats 900000
open Real

open LocalLegendre.Spectral

def floorLength (N e : ℝ) := N/N^(e/2)
def loss (e : ℝ) := 2/3 + 51*e/2

def expensive (N : ℕ) (e : ℝ) (k : ℕ) :=
  (range N).filter fun i => floorLength N e <
    chargeAt N e k (Spectral.edge N (i+1)) - chargeAt N e k (Spectral.edge N i)

theorem few_expensive {e : ℝ} (he : 0<e) (he' : e ≤ 1/10000) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ((expensive N e k).card:ℝ) ≤ (N:ℝ)^(loss e) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (charge_total he he' k),
    eventually_gt_atTop (1:ℕ)] with N total hn
  have h1 : 1 < (N:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans h1
  let W (i : ℕ) := chargeAt N e k (Spectral.edge N i)
  have hw : Monotone W := by
    intro i j hij
    exact charge_mono h1 (by unfold Spectral.edge; positivity) (edge_mono N hij) _ _
  have sum : ∑ _i ∈ expensive N e k, floorLength N e ≤ ∑ i ∈ range N,(W (i+1)-W i) := by
    have sub : expensive N e k ⊆ range N := filter_subset _ _
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => sub_nonneg.mpr (hw (Nat.le_succ _))))
    exact sum_le_sum fun i hi => (mem_filter.mp hi).2.le
  rw [sum_const,nsmul_eq_mul,sum_range_sub] at sum
  unfold W at sum
  rw [show Spectral.edge N 0 = (N:ℝ)^2 by simp [Spectral.edge],
    show Spectral.edge N N = 4*(N:ℝ)^2 by unfold Spectral.edge; ring] at sum
  have fp : 0<floorLength N e := by unfold floorLength; positivity
  apply le_of_mul_le_mul_right _ fp
  apply (sum.trans total).trans_eq
  have eq : (N:ℝ)^(loss e)=(N:ℝ)^(2/3+25*e)*(N:ℝ)^(e/2) := by
    rw [←Real.rpow_add np,loss]
    congr 1
    ring
  rw [eq,floorLength]
  field_simp

theorem edge_range {N i : ℕ} (hi : i<N) :
    (N:ℝ)^2 ≤ Spectral.edge N i ∧ Spectral.edge N (i+1) ≤ 4*(N:ℝ)^2 := by
  refine ⟨(show (N:ℝ)^2 ≤ Spectral.edge N 0 by simp [Spectral.edge]).trans (edge_mono N (Nat.zero_le _)),?_⟩
  apply (edge_mono N (Nat.succ_le_of_lt hi)).trans
  unfold Spectral.edge
  linarith

theorem by_length {e : ℝ} (he : 0<e) (he' : e ≤ 1/10000) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ x y : ℝ, (N:ℝ)^2 ≤ x → x≤y → y≤4*(N:ℝ)^2 →
      (log N)^k * discrepancy x y ≤ 2*(y-x) +
        (chargeAt N e k y - chargeAt N e k x) + 2*floorLength N e := by
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [gn.eventually (budget_charge he he' k),
    gn.eventually (scaled_errors he (by linarith) k),eventually_gt_atTop (1:ℕ)]
    with N h g hn
  have h1 : 1<(N:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans h1
  have xp : 0<(N:ℝ)^2 := by positivity
  intro x y hx xy hy
  have d := variation xp (xp.trans_le hx) xy ((N:ℝ)^(1+e))
  unfold floorLength
  linarith only [mul_le_mul_of_nonneg_left d (pow_nonneg (log_pos h1).le k),
    h x y hx xy hy, g x ⟨hx,xy.trans hy⟩,g y ⟨hx.trans xy,hy⟩]

theorem local_bounds {e : ℝ} (he : 0<e) (he' : e ≤ 1/10000) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ i < N, i ∉ expensive N e k →
      ∀ x y : ℝ, Spectral.edge N i ≤ x → x≤y → y≤Spectral.edge N (i+1) →
      (log N)^k * discrepancy x y ≤ 2*(y-x)+3*floorLength N e := by
  filter_upwards [by_length he he' k,eventually_gt_atTop (1:ℕ)] with N h hn
  have h1 : 1<(N:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans h1
  intro i hi good x y hx xy hy
  obtain ⟨a,b⟩ := edge_range hi
  have u : chargeAt N e k (Spectral.edge N (i+1))-chargeAt N e k (Spectral.edge N i) ≤ floorLength N e :=
    le_of_not_gt (fun v => good (mem_filter.mpr ⟨mem_range.mpr hi,v⟩))
  have l := charge_mono h1 (by unfold Spectral.edge; positivity) hx e k
  have r := charge_mono h1 (lt_of_lt_of_le (by positivity) (a.trans (hx.trans xy))) hy e k
  linarith only [h x y (a.trans hx) xy (hy.trans b),u,l,r]

theorem packed_bounds {e : ℝ} (he : 0<e) (he' : e ≤ 1/10000) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ i < N, i ∉ expensive N e k →
      ∀ (m : ℕ) (x y : ℕ → ℝ), Packed (Spectral.edge N i) (Spectral.edge N (i+1)) m x y →
      (log N)^k * (∑ j ∈ range m,discrepancy (x j) (y j)) ≤
      2*(∑ j ∈ range m,(y j-x j)) + (2*m+1)*floorLength N e := by
  filter_upwards [by_length he he' k,eventually_gt_atTop (1:ℕ)] with N h hn
  have h1 : 1<(N:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans h1
  intro i hi good m x y hp
  obtain ⟨a,b⟩ := edge_range hi
  have u : chargeAt N e k (Spectral.edge N (i+1))-chargeAt N e k (Spectral.edge N i) ≤ floorLength N e :=
    le_of_not_gt (fun v => good (mem_filter.mpr ⟨mem_range.mpr hi,v⟩))
  have mono : MonotoneOn (chargeAt N e k) (Set.Icc (Spectral.edge N i) (Spectral.edge N (i+1))) :=
    fun _ hx _ _ hx' => charge_mono h1 (lt_of_lt_of_le (by positivity) (a.trans hx.1)) hx' e k
  have t := (telescoping hp mono (edge_mono N (Nat.le_succ _))).trans u
  have d := sum_le_sum (s:=range m) (fun j hj => by
    obtain ⟨l,p,r⟩ := hp.1 j (mem_range.mp hj)
    exact h (x j) (y j) (a.trans l) p (r.trans b))
  rw [sum_add_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    sum_const,nsmul_eq_mul,card_range] at d
  linarith only [d,t]

#print axioms few_expensive
#print axioms local_bounds
#print axioms packed_bounds
end LocalLegendre.Amplify
