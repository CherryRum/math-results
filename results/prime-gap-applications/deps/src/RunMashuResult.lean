import RunMashuRange
noncomputable section
namespace LocalLegendre.RunMashu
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


theorem negligible (X : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,X*(log n)^k≤ n := by
  have t := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have v := t.const_mul X
  rw [mul_zero] at v
  filter_upwards [eventually_gt_atTop 0,v.eventually (ge_mem_nhds zero_lt_one)] with n p q
  change X*((log n)^k/(1*(n:ℝ)+0))≤1 at q
  rwa [one_mul,add_zero,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at q

theorem uniform (hr : RealWeil) (f : 0<F) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop,full n F K := by
  obtain ⟨m,h⟩ := eventually_atTop.1 (RunHokendake.uniform hr)
  have v := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [v.eventually_gt_atTop 0,v.eventually_ge_atTop (2*log F),
    ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp v).eventually_ge_atTop
      (4*K*(log F)^2),negligible ((F:ℝ)*K^4) 8,
    eventually_gt_atTop 0,eventually_ge_atTop (F*m)] with n a b c d p y
  exact cover p f (fun M u => h M (Nat.le_of_mul_le_mul_left (y.trans u) f))
    (fun w z => sufficient a b c d z)

#print axioms negligible
#print axioms uniform
end LocalLegendre.RunMashu
