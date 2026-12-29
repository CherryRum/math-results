import RunAkkeshiLog
noncomputable section
namespace LocalLegendre.RunAkkeshi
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

open RunNishiazuma (control)

open RunTakamatsudake (accurate measure len)
variable {G : ℝ}

open RunNorikuraKogen (Big chunk rate Windows)


open RunKurobegoro (closed left right)
variable {c : ℝ}

open PrimeGaps (RealWeil)
open RunKoshimizu (Region)
open RunShibetsu (index size Good)
open RunUtoro (allowance)

open RunNotsuke (error cost)


theorem subroot (p : 0<ε) :
    ∀ᶠ c : ℝ in atTop,limit c≤ε*√c := by
  have y := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_sqrt_atTop).eventually_ge_atTop 1,
    y.eventually (ge_mem_nhds (by positivity : (0:ℝ)<ε/500000000000000))] with c h t g
  change log (√c) / √c ≤ ε/500000000000000 at g
  change 1≤ log (√c) at t
  have a : 0< c := zero_lt_one.trans_le h
  have b : 1+c≤(2*√c)^2 := by nlinarith only [sq_sqrt a.le,h]
  have z := log_le_log (by positivity : 0<1+c) b
  rw [log_pow,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at z
  rw [div_le_div_iff₀ (by positivity) (by norm_num)] at g
  unfold limit
  linarith only [g,t,z,Real.log_two_lt_d9]

theorem vanishing (hr : RealWeil) (p : 0<ε) :
    ∀ᶠ c : ℝ in atTop,∀ᶠ x : ℝ in atTop,error x c≤ε*√c := by
  filter_upwards [subroot p,eventually_ge_atTop 0] with c h y
  filter_upwards [compact hr c] with x g
  exact (g c y le_rfl).trans h

#print axioms subroot
#print axioms vanishing
end LocalLegendre.RunAkkeshi
