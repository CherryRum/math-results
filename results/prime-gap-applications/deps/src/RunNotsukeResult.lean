import RunNotsukeReduce
noncomputable section
namespace LocalLegendre.RunNotsuke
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


theorem real (hr : RealWeil) (k : ℕ) : ∀ᶠ x : ℝ in atTop,
    ∀c : ℝ,1≤ c → c≤(2:ℝ)^k → error x c≤ cost k := by
  filter_upwards [tendsto_sqrt_atTop.eventually (rows hr k),eventually_ge_atTop 1] with x y a c p u
  have t := y c p u
  change |closed ((√x)^2) (size (√x) c)-4*c|≤_ at t
  rw [sq_sqrt (zero_le_one.trans a)] at t
  have e : size (√x) c=c*√x*(log x)^2 := by
    rw [size,rate,log_sqrt (zero_le_one.trans a)]
    ring
  rwa [e] at t

theorem short (p : 0≤ c) (v : c≤1) (e : error x 1≤C) : error x c≤C+4 := by
  let u (z : ℝ) := z*√x*(log x)^2
  let I (z : ℝ) := (Finset.Icc ⌈x⌉₊ ⌊x+u z⌋₊).filter (fun m => ¬m.Prime ∧ 1< m)
  have s : I c⊆I 1 := by
    intro m a
    obtain ⟨l,r⟩ := mem_filter.mp a
    obtain ⟨a₁,a₂⟩ := mem_Icc.mp l
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨a₁,a₂.trans (Nat.floor_mono ?_)⟩,r⟩
    unfold u
    gcongr
  have m : closed x (u c)≤ closed x (u 1) :=
    sum_le_sum_of_subset_of_nonneg s (f:=fun i : ℕ => (i.minFac:ℝ)/i) (fun _ _ _ => by positivity)
  have y : 0≤ closed x (u c) := by unfold closed;exact sum_nonneg fun _ _ => by positivity
  change |closed x (u 1)-4*1|≤C at e
  change |closed x (u c)-4*c|≤C+4
  rw [abs_le]
  constructor <;> linarith only [p,v,m,y,(abs_le.mp e).2,(abs_nonneg _).trans e]

theorem base (hr : RealWeil) : ∀ᶠ x : ℝ in atTop,
    ∀c : ℝ,0≤ c → c≤1 → error x c≤ cost 0+4 := by
  filter_upwards [real hr 0] with x h c p u
  exact short p u (h 1 le_rfl (by simp))

#print axioms real
#print axioms short
#print axioms base
end LocalLegendre.RunNotsuke
