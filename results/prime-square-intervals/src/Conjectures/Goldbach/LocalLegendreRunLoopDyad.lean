import Conjectures.Goldbach.LocalLegendreRunLoopGrid

/-! A square of a polynomial on one octave is a sum of two dyadic blocks. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunLoop
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

open RunFifth (Packet Critical Crowd)
open RunFifth.Pairs (height)
open RunFlex.Pairs (slack Room room)
open RunShiftGrid (phase profile sample)
variable {N : ℝ} {T M P : ℕ} {A : ℕ → ℂ} {Z : Finset ℂ} {σ : ℝ} {J : Finset ℕ}

def wave (P : ℕ) (b : ℕ → ℂ) (j : ℕ) :=
  ∑ n ∈ Icc P (2*P), b n * phase j n

def piece (U : Finset ℕ) (b : ℕ → ℂ) (j : ℕ) :=
  ∑ n ∈ U, b n * phase j n

theorem separate {b : ℕ → ℂ} (m : 1 ≤ M) (low : ∀ n, n < M^2 → b n = 0) (j : ℕ) :
    dirichletPoly b ((2*M)^2) (axis j) =
      piece (Icc (M^2) (2*M^2)) b j + piece (Ioc (2*M^2) (4*M^2)) b j := by
  have l : 1 ≤ M^2 := Nat.one_le_pow 2 M m
  have e : (2*M)^2 = 4*M^2 := by ring
  have d : Disjoint (Icc (M^2) (2*M^2)) (Ioc (2*M^2) (4*M^2)) := by
    rw [disjoint_left]
    intro k i h
    exact (not_lt.mpr (mem_Icc.mp i).2) (mem_Ioc.mp h).1
  have a : Icc (M^2) (2*M^2) ∪ Ioc (2*M^2) (4*M^2) = Icc (M^2) (4*M^2) := by
    ext k
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  unfold piece dirichletPoly
  rw [←sum_union d,a,e]
  simp only [axis,phase,Complex.ofReal_natCast]
  symm
  apply sum_subset
  · exact Icc_subset_Icc l le_rfl
  intro n i h
  rw [low n (by rw [mem_Icc] at i h; omega),zero_mul]

theorem half_block {b : ℕ → ℂ} (m : 1 ≤ M) (low : ∀ n, n < M^2 → b n = 0)
    {V : ℝ} (h : ∀ j ∈ J, 2*V ≤ ‖dirichletPoly b ((2*M)^2) (axis j)‖) :
    ∃ (P : ℕ) (U K : Finset ℕ), M^2 ≤ P ∧ 2*P ≤ (2*M)^2 ∧ U ⊆ Icc P (2*P) ∧
      K ⊆ J ∧ J.card ≤ 2*K.card ∧ ∀ j ∈ K, V ≤ ‖piece U b j‖ := by
  let S := Icc (M^2) (2*M^2)
  let D := Ioc (2*M^2) (4*M^2)
  let E := J.filter fun j => V ≤ ‖piece S b j‖
  let F := J.filter fun j => ¬ V ≤ ‖piece S b j‖
  have t : E.card + F.card = J.card := card_filter_add_card_filter_not ..
  have a : (2*M)^2 = 4*M^2 := by ring
  by_cases r : J.card ≤ 2*E.card
  · exact ⟨M^2,S,E,le_rfl,by omega,Subset.rfl,filter_subset ..,r,
      fun _ i => (mem_filter.mp i).2⟩
  refine ⟨2*M^2,D,F,by omega,by omega,?_,filter_subset ..,by omega,?_⟩
  · intro n i
    obtain ⟨x,y⟩ := mem_Ioc.mp i
    rw [mem_Icc]
    omega
  intro j i
  obtain ⟨u,v⟩ := mem_filter.mp i
  have w := h j u
  rw [separate m low] at w
  have e : 2*V ≤ ‖piece S b j‖ + ‖piece D b j‖ := w.trans (norm_add_le ..)
  linarith

def normalized (N : ℝ) (U : Finset ℕ) (b : ℕ → ℂ) (n : ℕ) :=
  if n ∈ U then b n / ((slack N:ℂ)^4) else 0

theorem norm_piece {U : Finset ℕ} (v : U ⊆ Icc P (2*P)) (b : ℕ → ℂ) (j : ℕ) :
    wave P (normalized N U b) j = piece U b j / ((slack N:ℂ)^4) := by
  unfold wave normalized piece
  rw [sum_div,←sum_subset v (f:=fun n => (if n ∈ U then b n / ((slack N:ℂ)^4) else 0) * phase j n)
    (by intro n _ m; simp [m])]
  apply sum_congr rfl
  intro n i
  simp only [ite_eq_left i]
  ring

#print axioms separate
#print axioms half_block
#print axioms norm_piece
end LocalLegendre.RunLoop
