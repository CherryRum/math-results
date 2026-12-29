import RunMashuResult
import Mathlib.Data.Nat.Pairing
noncomputable section
namespace LocalLegendre.RunAkan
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

open RunHiziridake (Family moment rangeRow)

open RunHokendake (dyad diff)
open RunSaroma (discrepancy)
variable {F E h t : ℕ}

open RunMashu (full windows)


def apart (S : Finset ℕ) (A : ℕ → ℕ) (h : ℕ) :=
  ∀i∈S,∀j∈S,i< j → A j+h≤A i
def copies (S : Finset ℕ) (h : ℕ) :=
  (S ×ˢ range h).image (fun t => Nat.pair t.1 t.2)
def shift (A : ℕ → ℕ) (i : ℕ) := A i.unpair.1+i.unpair.2

theorem parts (t : i∈copies S h) : i.unpair.1∈S ∧ i.unpair.2< h := by
  obtain ⟨⟨a,b⟩,v,rfl⟩ := mem_image.mp t
  rw [Nat.unpair_pair]
  exact ⟨(mem_product.mp v).1,mem_range.mp (mem_product.mp v).2⟩

theorem give (S : Finset ℕ) (h : ℕ) (x : ℕ → ℝ) :
    ∑i∈copies S h,x i.unpair.1=h*∑i∈S,x i := by
  rw [copies,sum_image,sum_product,mul_sum]
  · exact sum_congr rfl fun i _ => by simp
  rintro ⟨i,j⟩ _ ⟨k,l⟩ _ e
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (show Nat.pair i j=Nat.pair k l from e)
  rfl

theorem injection (g : apart S A h) : Set.InjOn (shift A) (copies S h) := by
  intro i u j v e
  obtain ⟨a,b⟩ := parts u
  obtain ⟨c,d⟩ := parts v
  unfold shift at e
  have y : i.unpair.1=j.unpair.1 := by
    rcases lt_trichotomy i.unpair.1 j.unpair.1 with l|l|l
    · have := g _ a _ c l;omega
    · exact l
    · have := g _ c _ a l;omega
  rw [y] at e
  have w : i.unpair=j.unpair := Prod.ext y (Nat.add_left_cancel e)
  exact (Nat.pair_unpair i).symm.trans (by rw [w,Nat.pair_unpair])

#print axioms parts
#print axioms give
#print axioms injection
end LocalLegendre.RunAkan
