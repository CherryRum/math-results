import Conjectures.Goldbach.LocalLegendreRunShiftGridRectangle

/-! Consecutive finite sets of integers, including empty intersections. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunCurveBox
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {l r h e g q A B a b c D M : ℕ} {X Y : Finset ℕ} {v s : ℝ}

def segment (X : Finset ℕ) :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c : ℕ, a ≤ c → c ≤ b → c ∈ X

theorem segment_icc (a b : ℕ) : segment (Icc a b) :=
  fun _ i _ j _ p q => mem_Icc.mpr ⟨(mem_Icc.mp i).1.trans p,q.trans (mem_Icc.mp j).2⟩

theorem endpoints (k : segment X) (u : X.Nonempty) :
    ∃ a b, a ∈ X ∧ b ∈ X ∧ a ≤ b ∧ X = Icc a b := by
  obtain ⟨a,i,p⟩ := exists_min_image X id u
  obtain ⟨b,j,q⟩ := exists_max_image X id u
  refine ⟨a,b,i,j,p b j,?_⟩
  ext c
  exact ⟨fun m => mem_Icc.mpr ⟨p c m,q c m⟩,fun m =>
    k _ i _ j _ (mem_Icc.mp m).1 (mem_Icc.mp m).2⟩

theorem describe (k : segment X) : ∃ a, X = Ico a (a+X.card) := by
  rcases X.eq_empty_or_nonempty with z|z
  · exact ⟨0,by simp [z]⟩
  obtain ⟨a,b,_,_,h,rfl⟩ := endpoints k z
  refine ⟨a,?_⟩
  rw [Nat.card_Icc]
  ext n
  simp only [mem_Ico,mem_Icc]
  omega

theorem shifted_sum {α : Type*} [AddCommMonoid α] (k : X = Ico a (a+X.card)) (f : ℕ → α) :
    ∑ b ∈ X,f b = ∑ j ∈ range X.card, f (a+j) := by
  conv_lhs => rw [k,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]

theorem card_positive_interval (s : X ⊆ Icc l r) (p : 1 ≤ l) : X.card ≤ r :=
  (card_le_card s).trans (by rw [Nat.card_Icc];omega)

theorem spread (k : segment X) (m : a ∈ X) (n : b ∈ X) : b < a+X.card := by
  obtain ⟨t,s⟩ := describe k
  have j := mem_Ico.mp (s ▸ n : b ∈ Ico t (t+X.card))
  have i := mem_Ico.mp (s ▸ m : a ∈ Ico t (t+X.card))
  omega

#print axioms segment_icc
#print axioms endpoints
#print axioms describe
#print axioms shifted_sum
#print axioms card_positive_interval
#print axioms spread
end LocalLegendre.RunCurveBox
