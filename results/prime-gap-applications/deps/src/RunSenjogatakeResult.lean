import RunSenjogatakeEnergy
noncomputable section
namespace LocalLegendre.RunSenjogatake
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


def control (N : ℕ) := ∀(Y : ℝ) (S : Finset ℕ) (A R : ℕ → ℕ),
    Size N Y → Set.InjOn A S →
    (∀i∈S,R i∈Ico N (2*N) ∧ Segment (R i) (A i) (A i)) →
    RunKitadake.cost S (atoms N) angle wt (fun i => cut (A i)) (fun i => R i)
      (tube (scale N Y)) (rad N Y) (70656*Y*(log N)^2)

theorem cost (hr : RealWeil) : ∀ᶠ N : ℕ in atTop,control N := by
  have z := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [diagonal hr,z.eventually_ge_atTop 16] with N d p Y S A R f i j x u
  change 16≤ log N at p
  have b (k : ℕ) :
      ∑a∈S with A a%step Y=k,localCost N (R a) Y (x a)≤256*(log N)^2 := by
    refine bound (A:=A) hr f p (d Y f) ?_ (RunAinodake.fiber Y i k)
    intro a e
    have l := (mem_filter.mp e).1
    exact ⟨(j a l).1,(j a l).2,u a l⟩
  have w := sum_le_sum (s:=range (step Y)) fun k _ => b k
  have t (a : ℕ) (_ : a∈S) : A a%step Y∈range (step Y) :=
    mem_range.mpr (Nat.mod_lt _ (fit f).2.2.1)
  rw [sum_fiberwise_of_maps_to t,sum_const,nsmul_eq_mul,card_range] at w
  apply le_trans w
  linarith only [mul_le_mul_of_nonneg_right (fit f).2.2.2.2 (sq_nonneg (log N))]

#print axioms cost
end LocalLegendre.RunSenjogatake
