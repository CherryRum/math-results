import Conjectures.Goldbach.LocalLegendreSpectralSquares

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

/-- A finite ordered list of disjoint subintervals, with possible shared endpoints. -/
def Packed (l r : ℝ) (m : ℕ) (x y : ℕ → ℝ) : Prop :=
  (∀ j < m, l ≤ x j ∧ x j ≤ y j ∧ y j ≤ r) ∧
  (∀ j, j+1 < m → y j ≤ x (j+1))

theorem telescoping {m : ℕ} {l r : ℝ} {x y : ℕ → ℝ} (h : Packed l r m x y)
    {W : ℝ → ℝ} (hw : MonotoneOn W (Set.Icc l r)) (hl : l ≤ r) :
    ∑ j ∈ range m, (W (y j)-W (x j)) ≤ W r-W l := by
  have step : ∀ i < m, ∑ j ∈ range (i+1), (W (y j)-W (x j)) ≤ W (y i)-W l := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨a,b,c⟩ := h.1 0 hi
      rw [sum_range_succ,range_zero,sum_empty,zero_add]
      exact sub_le_sub le_rfl (hw ⟨le_rfl,hl⟩ ⟨a,b.trans c⟩ a)
    | succ i ih =>
      intro hi
      have hi' : i < m := by omega
      obtain ⟨a,b,c⟩ := h.1 i hi'
      obtain ⟨d,e,f⟩ := h.1 (i+1) hi
      have hh := hw ⟨a.trans b,c⟩ ⟨d,e.trans f⟩ (h.2 i hi)
      rw [sum_range_succ]
      linarith only [ih hi',hh]
  cases m with
  | zero =>
    rw [range_zero,sum_empty]
    exact sub_nonneg.mpr (hw ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hl)
  | succ i =>
    obtain ⟨a,b,c⟩ := h.1 i (Nat.lt_succ_self _)
    exact (step i (Nat.lt_succ_self _)).trans
      (sub_le_sub (hw ⟨a.trans b,c⟩ ⟨hl,le_rfl⟩ c) le_rfl)

def overloaded (N b : ℕ) (γ : ℝ) :=
  (range N).filter fun i => ∃ (m : ℕ) (x y : ℕ → ℝ),
    (m:ℝ) ≤ (N:ℝ)^γ ∧ Packed (edge N i) (edge N (i+1)) m x y ∧
    (N:ℝ)/(log N)^b < ∑ j ∈ range m, discrepancy (x j) (y j)

theorem pack_charge {N i b : ℕ} {γ B T E : ℝ} (hn : 0 < (N:ℝ)) (hb : 0<B) (he : 0<E)
    (hr : ∀ x ∈ Set.Icc ((N:ℝ)^2) (4*(N:ℝ)^2), B*‖remZ ((N:ℝ)^2) T x‖ ≤ E)
    (hi : i ∈ overloaded N b γ) :
    B*((N:ℝ)/(log N)^b) ≤
      B*budget ((N:ℝ)^2) T (edge N (i+1)) - B*budget ((N:ℝ)^2) T (edge N i)
        + 2*(N:ℝ)^γ*E := by
  obtain ⟨hi,m,x,y,hm,hp,hd⟩ := mem_filter.mp hi
  let X := (N:ℝ)^2
  let W := budget X T
  have xp : 0<X := by unfold X; positivity
  have lo : X ≤ edge N i := by
    exact (show X ≤ edge N 0 by simp [edge,X]).trans (edge_mono N (Nat.zero_le _))
  have up : edge N (i+1) ≤ 4*X := by
    apply (edge_mono N (Nat.succ_le_of_lt (mem_range.mp hi))).trans
    dsimp [edge,X]
    linarith
  have hw : MonotoneOn W (Set.Icc (edge N i) (edge N (i+1))) :=
    fun _ hx _ _ h => budget_mono xp (xp.trans_le (lo.trans hx.1)) h T
  have step (j : ℕ) (hj : j ∈ range m) :
      B*discrepancy (x j) (y j) ≤ B*(W (y j)-W (x j))+2*E := by
    obtain ⟨a,c,d⟩ := hp.1 j (mem_range.mp hj)
    have h1 := lo.trans a
    have h2 := d.trans up
    have hv := variation xp (xp.trans_le h1) c T
    unfold W
    linarith only [mul_le_mul_of_nonneg_left hv hb.le,
      hr (x j) ⟨h1,c.trans h2⟩,hr (y j) ⟨h1.trans c,h2⟩]
  apply (mul_le_mul_of_nonneg_left hd.le hb.le).trans
  rw [Finset.mul_sum]
  apply (sum_le_sum step).trans
  rw [sum_add_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul,card_range]
  have ht := telescoping hp hw (edge_mono N (Nat.le_succ _))
  change _ ≤ B*W _ - B*W _ + _
  linarith only [mul_le_mul_of_nonneg_left ht hb.le,mul_le_mul_of_nonneg_right hm he.le]


/-- A separate adversarial choice of up to N^γ tests in each retained square.
The bound is on the SUM of absolute deviations, with no cancellation. -/
theorem packing_bound {γ : ℝ} (hg : 0 ≤ γ) (hu : γ < 2/3) (a b : ℕ) :
    ∀ᶠ N : ℕ in atTop, (log N)^a * (overloaded N b γ).card ≤ (N:ℝ) := by
  let α := (1+γ)/2
  let τ := (α/2+5/12)/2
  let k := a+b+1
  have ha : 0<α := by unfold α; linarith
  have ha' : α < 5/6 := by unfold α; linarith
  have ht : 0<τ := by unfold τ; linarith
  have ht' : τ < 5/12 := by unfold τ; linarith
  have hm : α < 2*τ := by unfold τ; linarith
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have gx := (tendsto_pow_atTop (by decide : 2≠(0:ℕ))).comp gn
  filter_upwards [gx.eventually (budget_bound ht ht' k),
    gx.eventually (remainder_bound ht ht' hm k),eventually_gt_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp gn).eventually_ge_atTop 4] with N hb hr hn hl
  let X := (N:ℝ)^2
  let T := height τ X
  let B := (log X)^k
  let W (i : ℕ) := B*budget X T (edge N i)
  let E := X/X^α
  let cost (i : ℕ) := W (i+1)-W i+2*(N:ℝ)^γ*E
  have hn1 : 1 < (N:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans hn1
  have xp : 0<X := by unfold X; positivity
  have hl' : 4 ≤ log N := hl
  have lp : 0 < log N := by linarith
  have ll : log N ≤ log X := Real.log_le_log np (by unfold X; nlinarith)
  have bp : 0<B := pow_pos (lp.trans_le ll) _
  have ep : 0<E := by unfold E; positivity
  have em (x : ℝ) (hx : x ∈ Set.Icc X (4*X)) : B*‖remZ X T x‖ ≤ E := by
    apply (le_div_iff₀ (by positivity : 0<X^α)).mpr
    rw [mul_right_comm]
    exact hr x hx
  have cp (i : ℕ) : 0 ≤ cost i := by
    have hx : 0 < edge N i := by unfold edge; positivity
    have hw : W i ≤ W (i+1) := mul_le_mul_of_nonneg_left
      (budget_mono xp hx (edge_mono N (Nat.le_succ i)) T) bp.le
    exact add_nonneg (sub_nonneg.mpr hw) (by positivity)
  have total : ∑ i ∈ range N, cost i ≤ 4*X := by
    unfold cost
    rw [sum_add_distrib,sum_range_sub,sum_const,nsmul_eq_mul,card_range]
    have hw : W N - W 0 ≤ 2*X := by
      have h0 : edge N 0 = X := by simp [edge,X]
      have h1 : edge N N = 4*X := by unfold edge X; ring
      unfold W
      rw [h0,h1,←mul_sub]
      exact hb
    have hpow : X^α = (N:ℝ)*N^γ := by
      unfold X
      rw [←Real.rpow_natCast_mul np.le,show (↑(2:ℕ):ℝ)*α=1+γ by unfold α; norm_num; ring,
        Real.rpow_add np,Real.rpow_one]
    have he : (N:ℝ)*(2*N^γ*E) = 2*X := by
      unfold E
      rw [hpow]
      field_simp
    linarith
  have paid : ∑ _i ∈ overloaded N b γ, B*((N:ℝ)/(log N)^b) ≤ 4*X := by
    apply le_trans _ total
    apply (sum_le_sum (g:=cost) (fun i hi => pack_charge np bp ep em hi)).trans
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => cp i)
  rw [sum_const,nsmul_eq_mul] at paid
  have hh := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lp.le ll k)
      (show 0 ≤ (N:ℝ)/(log N)^b by positivity))
    (Nat.cast_nonneg (overloaded N b γ).card)).trans paid
  unfold X k at hh
  rw [pow_succ,pow_add] at hh
  field_simp at hh
  apply le_of_mul_le_mul_left _ lp
  linarith only [hh,mul_le_mul_of_nonneg_right hl' np.le]

end LocalLegendre.Spectral
