import RunHokendakeBudget
noncomputable section
namespace LocalLegendre.RunHokendake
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


def dyad (M : ℕ) := ∀ (w : ℕ) (S : Finset ℕ) (A B : ℕ → ℕ),
    0< w → w^4≤M → Set.InjOn A S → Set.InjOn B S →
    (∀i∈S,M≤A i ∧ A i≤2*M ∧ A i≤B i ∧ B i≤A i+w) →
    ∑i∈S,(diff (A i) (B i))^2≤129000000*M*w

theorem frame (m : 16≤M.sqrt) (p : moment M.sqrt) : dyad M := by
  intro w S A B u v a b d
  have l : w^2≤M.sqrt := Nat.le_sqrt'.mpr (by rw [←pow_mul];exact v)
  have e : 2*M<(2*M.sqrt)^2 := by
    have g : M<(M.sqrt+1)^2 := Nat.lt_succ_sqrt' _
    nlinarith
  have y : Family M.sqrt w S A B := by
    refine ⟨m,u,l,fun i j => ?_,fun _ k => (d _ k).2.2,a,b⟩
    exact mem_Ico.mpr ⟨(Nat.sqrt_le' _).trans (d i j).1,(d i j).2.1.trans_lt e⟩
  exact (budget p y).trans (by
    have t : (M.sqrt:ℝ)^2≤M := by exact_mod_cast Nat.sqrt_le' M
    gcongr)

theorem uniform (hr : RealWeil) : ∀ᶠ M : ℕ in atTop,dyad M := by
  have t : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n^2)).mono fun _ h => Nat.le_sqrt'.mpr h
  filter_upwards [t.eventually (RunHiziridake.uniform hr),t.eventually_ge_atTop 16] with M p h
  exact frame h p

#print axioms frame
#print axioms uniform
end LocalLegendre.RunHokendake
