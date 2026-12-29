import RunHiuchigatakeRows
noncomputable section
namespace LocalLegendre.RunHiuchigatake
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (Fits band count scale first second length)

open RunTakaozan (pad sumPairs)


open RunTakaozan (pool cross)
variable {m₁ : ℕ}

open RunNantaisan (composites central unit total amount)
open RunNishiazuma (Range)

open RunNikkoshirane (high low)
open RunNakakoshiki (cut)


theorem small (p : 0<F) : ∀ᶠ n : ℕ in atTop,∀w a b : ℕ,Range n w a b → 4≤ w →
    (F:ℝ)*total (low n F a b)*(log n)^2≤30002*w := by
  filter_upwards [row p] with n h w a b g v
  have i : total (low n F a b)≤∑r∈Finset.Icc n (n+w),total (cut r (n/F)) := by
    apply le_trans _ (unionBound (fun r => cut r (n/F)) _)
    exact sum_le_sum_of_subset_of_nonneg (smallCover g v F) fun _ _ _ => by unfold unit;positivity
  have j := sum_le_sum (s:=Finset.Icc n (n+w)) fun r t => h r (mem_Icc.mp t).1
  rw [←sum_mul,←mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,show n+w+1-n=w+1 by omega,
    Nat.cast_add,Nat.cast_one] at j
  linarith only [j,mul_le_mul_of_nonneg_left i (show 0≤(F:ℝ)*(log n)^2 by positivity),
    show (4:ℝ)≤ w by exact_mod_cast v]

theorem all (p : 0<F) :
    ∀ᶠ n : ℕ in atTop,∀w a b : ℕ,Range n w a b → 4≤ w → 4*F≤ w → (log n)^2≤ w →
      (F:ℝ)*amount a b*(log n)^2≤F*total (central n F a b)*(log n)^2+30003*w := by
  filter_upwards [small p,eventually_ge_atTop (2*F^3)] with n h k w a b g v i t
  linarith only [RunNikkoshirane.reduce g v p k i t,h w a b g v]

#print axioms small
#print axioms all
end LocalLegendre.RunHiuchigatake
