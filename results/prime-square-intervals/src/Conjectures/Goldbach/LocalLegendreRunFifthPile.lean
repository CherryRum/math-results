import Conjectures.Goldbach.LocalLegendreRunFifthBulk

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


theorem collapse {B : ℝ} (p : ∀ z ∈ Z, |z.im| ≤ height N)
    (b : ∀ j, ((cell N Z j).card:ℝ)*Z.card ≤ B) (h : 0 ≤ B) :
    RunTandem.loadSq (cell N Z) (count N) ≤ B := by
  rcases Z.eq_empty_or_nonempty with e|e
  · simpa [RunTandem.loadSq,e,cell] using h
  have y : 0 < (Z.card:ℝ) := by exact_mod_cast card_pos.mpr e
  have t : ∑ j ∈ range (count N),((cell N Z j).card:ℝ) = Z.card := by
    have r := sum_fiberwise_of_maps_to (s:=Z) (t:=range (count N))
      (fun z i => RunFifth.Pairs.inside N (p z i)) (fun _ => (1:ℝ))
    simpa [cell] using r
  apply le_of_mul_le_mul_right _ y
  unfold RunTandem.loadSq
  rw [sum_mul,mul_comm B]
  conv_rhs => lhs; rw [←t]
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (b j) (Nat.cast_nonneg _)

/-- A single family of zeros, all detected by a fixed polynomial at the same height. -/
structure Packet (N : ℝ) (Z : Finset ℂ) (T M : ℕ) (σ : ℝ) (A : ℕ → ℂ) : Prop where
  scales : Scales N T
  length : 1 ≤ M
  bound : ∀ n, ‖A n‖ ≤ n.divisors.card
  start : ∀ n, n < M → A n = 0
  zeros : ∀ z ∈ Z, riemannZeta z=0 ∧ σ ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧
        z.im ≤ 2*T ∧ z.im ≤ height N
  hit : ∀ z ∈ Z, 1/(64*(1+log T)) ≤ ‖dirichletPoly A (2*M) z‖

def packed (N : ℝ) (Z : Finset ℂ) : Prop :=
  ∀ j : ℕ, (cell N Z j).Nonempty →
    N^(381/1000:ℝ) < (cell N Z j).card ∧ ((cell N Z j).card:ℝ) ≤ N^(413/1000:ℝ)

def Crowd (N : ℝ) : Prop :=
  ∃ (Z : Finset ℂ) (T M : ℕ) (σ : ℝ) (A : ℕ → ℂ),
    Packet N Z T M σ A ∧ Critical N M σ ∧
    N^(5925/10000:ℝ) < Z.card ∧ packed N Z

def Thin (N : ℝ) := ¬ Crowd N

def portion (N : ℝ) (Z : Finset ℂ) (P : ℕ → Prop) :=
  Z.filter fun z => P (index N z)

theorem portion_cell (N : ℝ) (Z : Finset ℂ) (P : ℕ → Prop) (j : ℕ) :
    cell N (portion N Z P) j = if P j then cell N Z j else ∅ := by
  ext z
  by_cases u : index N z = j
  · by_cases v : P j <;> simp [cell,portion,u,v]
  by_cases v : P j <;> simp [cell,portion,u,v]

theorem partition (N : ℝ) (Z : Finset ℂ) (P : ℕ → Prop) :
    RunTandem.loadSq (cell N Z) (count N) =
      RunTandem.loadSq (cell N (portion N Z P)) (count N) +
      RunTandem.loadSq (cell N (portion N Z (fun j => ¬P j))) (count N) := by
  unfold RunTandem.loadSq
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [portion_cell,portion_cell]
  by_cases v : P j <;> simp [v]

theorem concentrate {T M : ℕ} {σ B : ℝ} {A : ℕ → ℂ} (b : 0 ≤ B)
    (q : Packet N Z T M σ A) (thin : Thin N)
    (bound : ∀ U ⊆ Z, ∀ j : ℕ, ((cell N U j).card:ℝ)*U.card ≤ B ∨
      (Critical N M σ ∧ N^(5925/10000:ℝ) < U.card ∧
        N^(381/1000:ℝ) < (cell N U j).card ∧ ((cell N U j).card:ℝ) ≤ N^(413/1000:ℝ))) :
    RunTandem.loadSq (cell N Z) (count N) ≤ 2*B := by
  let P (j : ℕ) := B < ((cell N Z j).card:ℝ)*Z.card
  let U := portion N Z P
  let V := portion N Z (fun j => ¬ P j)
  have sub (R : ℕ → Prop) : portion N Z R ⊆ Z := filter_subset ..
  have u : U ⊆ Z := sub _
  have v : V ⊆ Z := sub _
  have hz (z : ℂ) (i : z ∈ Z) : |z.im| ≤ height N := by
    obtain ⟨_,_,_,p,_,h⟩ := q.zeros z i
    rwa [abs_of_nonneg ((Nat.cast_nonneg _).trans p)]
  have pack : packed N U := by
    intro j h
    unfold U at h ⊢
    rw [portion_cell] at h ⊢
    split at h
    · rename_i t
      rw [ite_eq_left t]
      exact ((bound Z (Subset.refl _) j).resolve_left (not_le.mpr t)).2.2
    simp at h
  have low : RunTandem.loadSq (cell N V) (count N) ≤ B := by
    apply collapse (fun z i => hz z (v i)) _ b
    intro j
    unfold V
    rw [portion_cell]
    split
    · rename_i t
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card v))
        (Nat.cast_nonneg (α:=ℝ) (cell N Z j).card)).trans (le_of_not_gt t)
    simpa using b
  have high : RunTandem.loadSq (cell N U) (count N) ≤ B := by
    apply collapse (fun z i => hz z (u i)) _ b
    intro j
    rcases bound U u j with e|⟨crit,size,_⟩
    · exact e
    exact False.elim (thin ⟨U,T,M,σ,A,
      ⟨q.scales,q.length,q.bound,q.start,fun z i => q.zeros z (u i),fun z i => q.hit z (u i)⟩,
      crit,size,pack⟩)
  rw [partition N Z P,two_mul]
  exact add_le_add high low

#print axioms collapse
#print axioms portion_cell
#print axioms partition
#print axioms concentrate
end LocalLegendre.RunFifth
