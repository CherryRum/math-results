import RunNotsukeResult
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


def limit (c : ℝ) := 100000000000000*(1+log (1+c))

theorem small (p : 0≤ c) : cost 0+4≤ limit c := by
  unfold cost allowance RunKimuaneppu.fee RunToyako.price RunOnumako.depth
    RunShikotsu.budget limit
  push_cast
  linarith only [log_nonneg (by linarith only [p] : 1≤1+c)]

theorem step (p : (2:ℝ)^k≤ c) : cost (k+1)≤ limit c := by
  have a := log_le_log (by positivity : (0:ℝ)<2^k) (show (2:ℝ)^k≤1+c by linarith only [p])
  rw [log_pow] at a
  have t : (0.5:ℝ)≤ log 2 := by linarith only [Real.log_two_gt_d9]
  have v := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) k)
  unfold cost allowance RunKimuaneppu.fee RunToyako.price RunOnumako.depth
    RunShikotsu.budget limit
  push_cast
  linarith only [a,v,Nat.cast_nonneg (α:=ℝ) k]

theorem dyadic (hr : RealWeil) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop,∀c : ℝ,0≤ c → c≤(2:ℝ)^k → error x c≤ limit c := by
  induction k with
  | zero =>
    filter_upwards [RunNotsuke.base hr] with x h c p u
    exact (h c p (by simpa using u)).trans (small p)
  | succ k ih =>
    filter_upwards [ih,RunNotsuke.real hr (k+1)] with x h t c p u
    rcases le_total c ((2:ℝ)^k) with l|l
    · exact h c p l
    exact (t c ((one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans l) u).trans (step l)

theorem compact (hr : RealWeil) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop,∀c : ℝ,0≤ c → c≤C → error x c≤ limit c := by
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ)<2)
  filter_upwards [dyadic hr k] with x g c p u
  exact g c p (u.trans h.le)

#print axioms small
#print axioms step
#print axioms dyadic
#print axioms compact
end LocalLegendre.RunAkkeshi
