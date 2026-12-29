import RunWarusawaResult
import Mathlib.Data.Nat.Sqrt
noncomputable section
namespace LocalLegendre.RunHiziridake
open Finset Filter Real MeasureTheory
open PrimeGaps (RealWeil)
open scoped ContDiff ComplexConjugate Real ArithmeticFunction
open RunNami
open PrimeGaps.Wings (wt wt_nonneg)
open RunClove RunThyme
open RunTulsi (kernel)
variable {J K U V s : ℕ} {Y α u v : ℝ} {S : Finset ℕ} {x : ℕ → ℝ}
open scoped Classical Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {N n m p q r M D d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C δ κ ρ θ : ℝ}


variable {R A B : ℕ → ℕ}
open RunKitadake (Around)

open RunAinodake (Size fit bounds Place Spaced rad scale step)
open RunTulsi (shrink swap)

variable {w : ℕ}

open RunShiomidake (Panel)

open RunArakawadake (rest residual)

open RunWarusawa (variance dev)


structure Family (N w : ℕ) (S : Finset ℕ) (A B : ℕ → ℕ) : Prop where
  start : 16≤N
  pos : 0< w
  small : w^2≤N
  band : ∀i∈S,A i∈Ico (N^2) ((2*N)^2)
  width : ∀i∈S,A i≤B i ∧ B i≤A i+w
  first : Set.InjOn A S
  second : Set.InjOn B S

theorem rangeRow (f : Family N w S A B) (h : i∈S) :
    (A i).sqrt∈Ico N (2*N) := by
  obtain ⟨x,y⟩ := mem_Ico.mp (f.band i h)
  exact mem_Ico.mpr ⟨Nat.le_sqrt'.mpr x,Nat.sqrt_lt'.mpr y⟩

theorem inner (f : Family N w S A B) :
    Panel N w (S.filter (fun i => B i<((A i).sqrt+1)^2)) (fun i => (A i).sqrt) A B := by
  have z := f.start
  refine ⟨by omega,f.pos,by nlinarith [f.small],fun i h => rangeRow f (mem_filter.mp h).1,
    fun i h => ?_,fun i h => (f.width i (mem_filter.mp h).1).2,
    f.first.mono (by exact filter_subset _ _),f.second.mono (by exact filter_subset _ _)⟩
  exact ⟨Nat.sqrt_le' _,(f.width _ (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

theorem count (f : Family N w S A B) (t : P⊆S)
    (e : ∀i∈P,((A i).sqrt+1)^2≤B i) (u : ∀i∈P,(A i).sqrt=r) : P.card≤ w := by
  have s : P.image A ⊆ Ico ((r+1)^2-w) ((r+1)^2) := by
    intro n k
    obtain ⟨i,h,rfl⟩ := mem_image.mp k
    have y := e i h
    rw [u _ h] at y
    have l := (f.width i (t h)).2
    exact mem_Ico.mpr ⟨by omega,(Nat.eq_sqrt'.mp (u i h).symm).2⟩
  have m := card_le_card s
  rw [card_image_of_injOn (f.first.mono (by exact t)),Nat.card_Ico] at m
  omega

#print axioms rangeRow
#print axioms inner
#print axioms count
end LocalLegendre.RunHiziridake
