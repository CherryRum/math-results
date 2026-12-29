import Conjectures.Goldbach.LocalLegendreRunFifthCurve
import Conjectures.Goldbach.LocalLegendreRunFifthPile

/-! Sum the subset-times-parent bounds over cells. The parent factor cancels exactly, including for overlapping dyadic witnesses. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
open LocalLegendre.Spectral (swallow)
open LocalLegendre.SplitLine (mass)
open LocalLegendre.Locality (pos_e small_e pay price census_at)
open LocalLegendre.RunFifth.Pairs (cell count index step weight squareMass height)
variable {N T d : ℝ} {S Z : Finset ℂ}

open private unit_interval_zero_count from AnalyticNumberTheory.PrimeDistribution.HuxleyDensity

theorem middle_count :
    ∀ᶠ N : ℝ in atTop, Thin N → ∀ {T M : ℕ} {σ : ℝ} {Z : Finset ℂ} {A : ℕ → ℂ},
      Scales N T → 1 ≤ M → suitable N M (1-σ) → σ ∈ Set.Icc (575/1000:ℝ) (84/100) →
      (∀ n, ‖A n‖ ≤ n.divisors.card) → (∀ n, n < M → A n = 0) →
      (∀ z ∈ Z,riemannZeta z=0 ∧ σ ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧
        z.im ≤ 2*T ∧ z.im ≤ height N) →
      (∀ z ∈ Z,1/(64*(1+log T)) ≤ ‖dirichletPoly A (2*M) z‖) →
      RunTandem.loadSq (cell N Z) (count N) ≤ N^(39975/10000*(1-σ)+3*Locality.e) := by
  obtain ⟨K,hK,h⟩ := unit_interval_zero_count
  filter_upwards [RunTandem.room,split_count hK,(tendsto_rpow_atTop pos_e).eventually_ge_atTop 2] with N n g two thin T M σ Z A t m r s a b v f
  have pos : positive Z := fun z i => (Nat.cast_nonneg _).trans (v z i).2.2.2.1
  have tt : 1 ≤ T := by exact_mod_cast (width_one n.base).trans t.lo
  have k := h tt (by linarith [s.1] : 1/2 ≤ σ) Z (fun z i => by
    obtain ⟨c,d,w,l,y,_⟩ := v z i
    exact ⟨c,d,w,l,y⟩)
  have bound : Packet N Z T M σ A := ⟨t,m,a,b,v,f⟩
  have np := zero_lt_one.trans_le n.base
  let B := N^(39975/10000*(1-σ)+2*Locality.e)
  apply le_trans (concentrate (by unfold B; positivity : 0 ≤ B) bound thin ?_)
  · apply (mul_le_mul_of_nonneg_right two (by unfold B; positivity : 0 ≤ B)).trans_eq
    unfold B
    rw [←Real.rpow_add np]
    congr 1
    ring
  intro U sub j
  have y : positive U := fun z i => pos z (sub i)
  apply g t m r s a b _ _ (fun z i => f z (sub i)) (filter_subset ..) (cell_window n y j)
  · intro z i
    obtain ⟨_,d,w,l,y,_⟩ := v z (sub i)
    exact ⟨⟨d,by linarith [s.1]⟩,l,y⟩
  intro w
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (k w)

#print axioms middle_count
end LocalLegendre.RunFifth
end

/-! All three routes contribute to the same sum of squared cell counts. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
open LocalLegendre.Spectral (swallow)
open LocalLegendre.SplitLine (mass)
open LocalLegendre.Locality (pos_e small_e pay price census_at)
open LocalLegendre.RunFifth.Pairs (cell count index step weight squareMass height)
variable {N T d : ℝ} {S Z : Finset ℂ}

open RunQuarter (smallX limit difficult)

theorem curved_count :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d : ℝ} {Z : Finset ℂ},
      RunShiftGrid.Regime N T i a → d ∈ Set.Icc (16/100:ℝ) (425/1000) →
      (∀ z ∈ Z,riemannZeta z=0 ∧ 1-d ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧
        z.im ≤ 2*T ∧ z.im ≤ height N) →
      (∀ z ∈ Z,RunShiftGrid.peak T i z) →
      RunTandem.loadSq (cell N Z) (count N) ≤ N^(39975/10000*d+3*Locality.e) := by
  filter_upwards [RunTandem.room,RunFifth.Grid.critical_count] with N n h T i a d Z g e z k
  have np := zero_lt_one.trans_le n.base
  have p : positive Z := fun x j => (Nat.cast_nonneg _).trans (z x j).2.2.2.1
  have hz (x : ℂ) (j : x ∈ Z) : |x.im| ≤ height N := by
    rw [abs_of_nonneg (p x j)]
    exact (z x j).2.2.2.2.2
  refine collapse hz (fun j => ?_) (by positivity)
  have y := h g e (Z:=Z) (fun x u => by
    obtain ⟨r,b,c,m,t,_⟩ := z x u
    exact ⟨r,b,c,m,t⟩) k (filter_subset ..) (cell_window n p j)
  exact y.trans (Real.rpow_le_rpow_of_exponent_le n.base (by linarith only [pos_e,e.1]))

#print axioms curved_count

theorem hard_bill :
    ∀ᶠ N : ℝ in atTop, Thin N → ∀ {T : ℕ} {d : ℝ} {S : Finset ℂ}, Scales N T →
      d ∈ Set.Icc (16/100:ℝ) (425/1000) → zone N d S →
      (∀ z ∈ S,(T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) → (∀ z ∈ S,difficult T z) →
      bill N S ≤ N^(39976/10000*d+6*Locality.e) := by
  filter_upwards [RunFifth.Pairs.zeros,middle_count,curved_count,with_multiplicity,pay 1 (by norm_num : (0:ℝ)<4)]
    with N paired cross curved m g thin T d S s e q l b
  let A := inghamRieszCoeff (smallX T) (limit T)
  let U := ⌊limit T⌋₊
  let J := Ingham.blocks (smallX T) U
  let F (i : ℕ) := S.filter (fun z => 1/(64*(1+log T)) ≤ ‖dirichletPoly (Ingham.blockCoeff A (smallX T) U i) (2*2^i) z‖)
  have np := zero_lt_one.trans_le s.base
  have t := (width_one s.base).trans s.lo
  have tp := zero_lt_one.trans_le t
  have ut : (U:ℝ) ≤ T := (Nat.floor_le (by unfold limit; positivity : 0 ≤ limit T)).trans
    ((Real.rpow_le_rpow_of_exponent_le t (by norm_num : (51/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have uh : 1 ≤ U := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow t (by norm_num))
  have up : 0 < (U:ℝ) := Nat.cast_pos.mpr uh
  have js : (J.card:ℝ) ≤ N^Locality.e := by
    apply (Ingham.block_count uh).trans
    have k := g t s.hi
    rw [pow_one] at k
    linarith only [k,Real.log_le_log up ut,log_nonneg t]
  have sub (i : ℕ) (_ : i ∈ J) : F i ⊆ S := filter_subset ..
  have cover (z : ℂ) (j : z ∈ S) : ∃ i ∈ J,z ∈ F i := by
    obtain ⟨i,u,w⟩ := b z j
    exact ⟨i,u,mem_filter.mpr ⟨j,w⟩⟩
  have ctl (i : ℕ) (j : i ∈ J) : bill N (F i) ≤ (N^Locality.e)^2*N^(39975/10000*d+3*Locality.e) := by
    apply (m (F i) (Subset.trans (sub i j) q.1)).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rcases (F i).eq_empty_or_nonempty with o|o
    · rw [o]
      have h : RunTandem.loadSq (cell N ∅) (count N) = 0 := by simp [RunTandem.loadSq,cell]
      rw [h];positivity
    obtain ⟨z,f⟩ := o
    have zeta (y : ℂ) (v : y ∈ F i) : riemannZeta y = 0 ∧ 1-d ≤ y.re ∧ y.re < 1 ∧
        (T:ℝ) ≤ y.im ∧ y.im ≤ 2*T ∧ y.im ≤ height N := by
      have a := sub i j v
      obtain ⟨p,_,r,w⟩ := mem_nontrivialZerosUpTo.mp (q.1 a)
      exact ⟨p,by linarith [q.2 y a],r,(l y a).1,(l y a).2,(le_abs_self _).trans w⟩
    have coeff := RunTandem.block_coeff
      (norm_inghamRieszCoeff (by unfold limit;positivity : 0 < limit T) (smallX T)) (smallX T) U i
    obtain ⟨bl,br⟩ := (mem_filter.mp j).2
    have l' : (smallX T:ℝ)+1 ≤ 2*((2^i:ℕ):ℝ) := by exact_mod_cast bl
    have u' : ((2^i:ℕ):ℝ) ≤ U := by exact_mod_cast br
    have lg : (T:ℝ)^(1/10000:ℝ) ≤ 2*((2^i:ℕ):ℝ) := (Nat.lt_floor_add_one _).le.trans l'
    have ug := u'.trans (Nat.floor_le (by unfold limit;positivity : 0 ≤ limit T))
    rcases choose s lg ug d with x | ⟨sd,x⟩ | ⟨a,al,ah,ap⟩
    · have y : suitable N (2^i) (1-(1-d)) := by rwa [sub_sub_cancel]
      have u := cross thin s (Nat.one_le_pow i 2 (by decide)) y
        (by constructor <;> linarith [e.1,e.2] : 1-d ∈ Set.Icc (575/1000:ℝ) (84/100))
        coeff.1 coeff.2 zeta (fun _ v => (mem_filter.mp v).2)
      rwa [sub_sub_cancel] at u
    · have u := paired (Nat.cast_le.mp t) s.hi (Nat.one_le_pow i 2 (by decide)) x
        (by constructor <;> linarith [sd,e.2] : 1-d ∈ Set.Icc (1/2:ℝ) (751/1000))
        coeff.1 coeff.2 zeta (fun _ v => (mem_filter.mp v).2)
      rw [sub_sub_cancel] at u
      exact u.trans (Real.rpow_le_rpow_of_exponent_le s.base (by linarith only [pos_e,e.1]))
    have reg : RunShiftGrid.Regime N T i a := by
      refine ⟨weaken s,?_,al,ah,j⟩
      unfold RunShiftGrid.edge
      push_cast at ap ⊢
      exact ap
    exact curved reg e zeta (fun _ v => (mem_filter.mp v).2)
  apply (bill_cover sub cover ctl).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) js 2)
    (by positivity : 0 ≤ (N^Locality.e)^2*N^(39975/10000*d+3*Locality.e))).trans
  rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np,←Real.rpow_add np]
  apply Real.rpow_le_rpow_of_exponent_le s.base
  push_cast
  unfold Locality.e; linarith only [e.1]

#print axioms hard_bill
end LocalLegendre.RunFifth
