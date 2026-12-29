import Conjectures.Goldbach.LocalLegendreRunTandemFibres

/-! On either side of the diagonal, the spacing cancels the common factor in the fibre bound. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunTandem
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}

def jump (P a b : ℕ) : ℝ := 2*P/((a-b:ℕ):ℝ)

def fee (U : ℝ) (P a b : ℕ) : ℝ :=
  (if a=b then U else 0) + (jump P a b + jump P b a)

theorem jump_nn (P a b : ℕ) : 0 ≤ jump P a b := by unfold jump; positivity

theorem fee_nn (w : 0 ≤ W) (P a b : ℕ) : 0 ≤ fee W P a b := by
  unfold fee
  exact add_nonneg (by split <;> first | exact w | exact le_rfl) (add_nonneg (jump_nn ..) (jump_nn ..))

theorem jump_sum {ι : Type*} {D : ℕ} (F : Finset ι) (f r : ι → ℕ)
    (p : 0 < g) (hi : ∀ i ∈ F, f i ≤ P)
    (h : ∀ i ∈ F, g ∣ f i - r i)
    (fib : ∀ k : ℕ, 0 < k → ∀ A ⊆ F, (∀ i ∈ A, f i = r i+k*g) →
      A.card ≤ D*g) :
    ∑ i ∈ F, jump P (f i) (r i) ≤ 2*(P:ℝ)*D*(1+log P) := by
  let idx (i : ι) := (f i-r i)/g
  let U := F.filter fun i => r i < f i
  have id (i : ι) (j : i ∈ U) : f i = r i+idx i*g := by
    obtain ⟨l,v⟩ := mem_filter.mp j
    unfold idx
    rw [Nat.div_mul_cancel (h i l)]
    omega
  have pos (i : ι) (j : i ∈ U) : 0 < idx i := by
    by_contra! e
    have y := id i j
    have u := (mem_filter.mp j).2
    rw [show idx i=0 by omega,zero_mul] at y
    omega
  have maps : ∀ i ∈ U, idx i-1 ∈ range P := by
    intro i j
    have v := (Nat.div_le_self (f i-r i) g).trans ((Nat.sub_le _ _).trans
      (hi i (mem_filter.mp j).1))
    change idx i ≤ P at v
    have u := pos i j
    exact mem_range.mpr (by omega)
  have hsum : ∑ i ∈ F,jump P (f i) (r i) = ∑ i ∈ U,jump P (f i) (r i) := by
    symm
    apply sum_subset (filter_subset ..)
    intro i j e
    have m : f i ≤ r i := le_of_not_gt (fun v => e (mem_filter.mpr ⟨j,v⟩))
    simp [jump,Nat.sub_eq_zero_of_le m]
  rw [hsum,←sum_fiberwise_of_maps_to maps]
  have u (k : ℕ) (_ : k ∈ range P) :
      ∑ i ∈ U.filter (fun i => idx i-1=k),jump P (f i) (r i) ≤
        2*(P:ℝ)*D*(1/((k:ℝ)+1)) := by
    let A := U.filter (fun i => idx i-1=k)
    have eq (i : ι) (j : i ∈ A) : f i = r i+(k+1)*g := by
      obtain ⟨l,v⟩ := mem_filter.mp j
      have y := pos i l
      rw [id i l,show idx i=k+1 by omega]
    have c := fib (k+1) (Nat.succ_pos _) A (fun _ j =>
      (mem_filter.mp (mem_filter.mp j).1).1) eq
    have w : (A.card:ℝ) ≤ (D:ℝ)*g := by exact_mod_cast c
    have z (i : ι) (j : i ∈ A) : jump P (f i) (r i) = 2*(P:ℝ)/(((k:ℝ)+1)*g) := by
      rw [jump,eq i j,Nat.add_sub_cancel_left]
      push_cast
      rfl
    rw [sum_congr (s₂:=A) rfl z,sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right w (by positivity)).trans_eq
    field_simp
  apply (sum_le_sum u).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,
    Nat.cast_add,Nat.cast_one,one_div] using harmonic_le_one_add_log P

#print axioms jump_nn
#print axioms fee_nn
#print axioms jump_sum
end LocalLegendre.RunTandem
