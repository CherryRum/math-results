import RunShiomidakeFrame
import RunNamiDiscrepancy
noncomputable section
namespace LocalLegendre.RunArakawadake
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


def residual (a b : ℕ) := (Ioc a b).filter (fun j => ¬j.Prime)
def rest (a b : ℕ) := ∑j∈residual a b,wt j
def full (r : ℕ) := rest (r^2) ((r+1)^2)

theorem nonnegative (a b : ℕ) : 0≤ rest a b :=
  sum_nonneg fun _ _ => wt_nonneg _

theorem sub (g : Segment r J K) :
    residual J K⊆residual (r^2) ((r+1)^2) := by
  intro n j
  obtain ⟨h,e⟩ := mem_filter.mp j
  obtain ⟨l,t⟩ := mem_Ioc.mp h
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨g.1.trans_lt l,t.trans g.2.2.le⟩,e⟩

theorem cap (g : Segment r J K) : rest J K≤ full r :=
  sum_le_sum_of_subset_of_nonneg (sub g) fun _ _ _ => wt_nonneg _

theorem bound (d : 4≤ r) : full r≤384*(log r)^2/r := by
  apply higher d (residual (r^2) ((r+1)^2))
  intro n h
  obtain ⟨l,t⟩ := mem_filter.mp h
  exact ⟨(mem_Ioc.mp l).1,(mem_Ioc.mp l).2,t⟩

theorem overlap (f : Panel N w S R A B) (P : Finset ℕ) (a : P⊆S) (m : ℕ) :
    (P.filter (fun i => m∈residual (A i) (B i))).card≤ w := by
  let T := P.filter fun i => m∈residual (A i) (B i)
  have y : T⊆S := (filter_subset _ _).trans a
  have g : T.image A⊆Ico (m-w) m := by
    intro n h
    obtain ⟨i,e,rfl⟩ := mem_image.mp h
    obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp e).2).1
    have := f.short i (y e)
    exact mem_Ico.mpr ⟨by omega,l⟩
  have t := card_le_card g
  rw [card_image_of_injOn (f.first.mono (by exact y)),Nat.card_Ico] at t
  change T.card≤ w
  omega

#print axioms nonnegative
#print axioms sub
#print axioms cap
#print axioms bound
#print axioms overlap
end LocalLegendre.RunArakawadake
