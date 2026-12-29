import Conjectures.Goldbach.LocalLegendreAmplifyBlock

/-! Sum the amplified bounds over the dyadic decomposition of HuxleyTypeI. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.Amplify
set_option maxHeartbeats 1300000

theorem amplified_count {e : ℝ} (he : valid e) {K : ℝ} (hK : 0<K) :
    ∃ m : ℕ, ∃ C > (0:ℝ), ∀ {T X U : ℕ}, 1≤T → 1≤U →
      ∀ {σ : ℝ}, σ∈Set.Icc (79/100:ℝ) 1 → (T:ℝ)^(short e) < (X:ℝ)+1 →
      (U:ℝ) ≤ (T:ℝ)^(lengthExp e (1-σ)) → ∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ n.divisors.card) →
      ∀ S : Finset ℂ, (∀ z∈S, σ ≤ z.re ∧ (T:ℝ)≤z.im ∧ z.im≤2*T) →
      (∀ u : ℝ, ((S.filter (fun z => u≤z.im ∧ z.im≤u+1)).card:ℝ) ≤ K*(1+Real.log T)) →
      (∀ z∈S, 1/8 ≤ ‖∑ n∈Ioc X U, a n*(n:ℂ)^(-z)‖) →
      (S.card:ℝ) ≤ C*(1+Real.log T)^(m+1)*(T:ℝ)^(rate e (1-σ)) := by
  obtain ⟨m,D,hD,hd⟩ := block_count he hK
  refine ⟨m,4*D,by positivity,?_⟩
  intro T X U hT hU σ hσ hX hUT a ha S hS hcell hdet
  let L := 1+Real.log T
  let W := (T:ℝ)^(rate e (1-σ))
  let J := Ingham.blocks X U
  let P (i : ℕ) (z : ℂ) := dirichletPoly (Ingham.blockCoeff a X U i) (2*2^i) z
  let F (i : ℕ) := S.filter fun z => 1/(64*L) ≤ ‖P i z‖
  have hTr : (1:ℝ)≤T := by exact_mod_cast hT
  have hT0 : 0<(T:ℝ) := by linarith
  have hUr : (1:ℝ)≤U := by exact_mod_cast hU
  have hL : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hTr]
  have hW : 0≤W := by dsimp [W]; positivity
  have hJ : (J.card:ℝ) ≤ 4*L := by
    have hlog := Real.log_le_log (by linarith : 0<(U:ℝ)) hUT
    rw [Real.log_rpow hT0] at hlog
    apply (Ingham.block_count hU).trans
    have u := (length_range he (by linarith [hσ.1] : 1-σ ≤ 21/100)).2.2.1
    dsimp [L]; nlinarith [Real.log_nonneg hTr]
  have hsub : S ⊆ J.biUnion F := by
    intro z hz
    rw [mem_biUnion]; by_contra! h
    have hp (i : ℕ) (hi : i∈J) : ‖P i z‖ ≤ 1/(64*L) := by
      apply le_of_not_ge
      exact fun hn => h i hi (mem_filter.mpr ⟨hz,hn⟩)
    have hv := hdet z hz
    rw [Ingham.tail_by_blocks] at hv
    have hh := (hv.trans (norm_sum_le ..)).trans (sum_le_sum hp)
    simp only [sum_const,nsmul_eq_mul] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hJ (by positivity))
    have hl : 4*L*(1/(64*L)) = (1/16:ℝ) := by field_simp; ring
    linarith only [hh',hl]
  have hb (i : ℕ) (hi : i ∈ J) : ((F i).card:ℝ) ≤ D*L^m*W := by
    obtain ⟨l,r⟩ := (mem_filter.mp hi).2
    have l' : (X:ℝ)+1 ≤ 2*((2^i:ℕ):ℝ) := by exact_mod_cast l
    have r' : ((2^i:ℕ):ℝ) ≤ U := by exact_mod_cast r
    have ha' (n : ℕ) : ‖Ingham.blockCoeff a X U i n‖ ≤ n.divisors.card := by
      unfold Ingham.blockCoeff
      split
      · exact ha n
      · rw [norm_zero]; positivity
    have lo (n : ℕ) (hn : n < 2^i) : Ingham.blockCoeff a X U i n = 0 := by
      unfold Ingham.blockCoeff
      split
      · rename_i h
        have w := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        rw [h.2.2] at w
        omega
      · rfl
    exact hd hT (Nat.one_le_pow i 2 (by decide)) hσ (hX.le.trans l') (r'.trans hUT)
      _ ha' lo (F i) (fun z hz => hS z (mem_filter.mp hz).1) (fun u =>
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset ..)))).trans (hcell u))
      (fun z hz => (mem_filter.mp hz).2)
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hc' : (S.card:ℝ) ≤ ∑ i∈J, ((F i).card:ℝ) := by exact_mod_cast hc
  have hh := hc'.trans (sum_le_sum hb)
  simp only [sum_const,nsmul_eq_mul] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_right hJ (by positivity))).trans_eq (by dsimp [L,W]; rw [pow_succ]; ring)

#print axioms amplified_count
end LocalLegendre.Amplify
