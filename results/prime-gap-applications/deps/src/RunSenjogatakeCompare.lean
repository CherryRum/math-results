import RunAinodakeResult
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


def probe (N : ℕ) (Y : ℝ) := shrink standard (scale N Y)

theorem support (f : Size N Y) :
    (probe N Y).rOut+(probe N Y).rOut=rad N Y :=
  (RunNami.radius (bounds f).2.2.1).trans (bounds f).2.2.2.1

theorem diagonal (hr : RealWeil) :
    ∀ᶠ N : ℕ in atTop,∀Y : ℝ,Size N Y →
      readout (kernel (probe N Y) (probe N Y)) 0≤ scale N Y*(3*log N) := by
  obtain ⟨B,_,g⟩ := RunTulsi.uniform_diag standard hr
  have z := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [z.eventually_ge_atTop (log 512+B)] with N j Y f
  change log 512+B≤ log N at j
  have n : (8:ℝ)≤N := by exact_mod_cast f.start
  have p := (fit f).1
  obtain ⟨l,e,u,_⟩ := bounds f
  have d := log_le_log u e
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at d
  refine (g (scale N Y) (by linarith only [l,n])).trans (mul_le_mul_of_nonneg_left ?_ u.le)
  norm_num [standard]
  linarith only [d,j]

theorem cross (hr : RealWeil) (f : Size N Y)
    (a : ∀i∈S,Place N Y (R i) (A i) (x i)) (g : Spaced S A Y)
    (i) (l : i∈S) (j) (k : j∈S) (e : i≠j) :
    readout (kernel (probe N Y) (probe N Y)) (x i-x j)≤16 := by
  have m := a i l
  have n := a j k
  rcases g i l j k e with h|h
  · rw [←neg_sub (x j),swap _ _ hr]
    exact far_cross _ _ ((support f).le.trans (RunAinodake.gap f m n h)) (RunAinodake.outer f m n)
  exact far_cross _ _ ((support f).le.trans (RunAinodake.gap f n m h)) (RunAinodake.outer f n m)

#print axioms support
#print axioms diagonal
#print axioms cross
end LocalLegendre.RunSenjogatake
