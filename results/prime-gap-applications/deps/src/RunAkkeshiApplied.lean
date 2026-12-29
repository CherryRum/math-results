import RunAkkeshiRate
import Main
import WeilUnderRH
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

theorem logarithmic (C : ℝ) :
    ∀ᶠ x : ℝ in atTop,∀c : ℝ,0≤c → c≤C →
    |(∑m∈(Finset.Icc ⌈x⌉₊ ⌊x+c*√x*(log x)^2⌋₊).filter (fun m => ¬m.Prime ∧ 1< m),
      (m.minFac:ℝ)/m)-4*c|≤100000000000000*(1+log (1+c)) :=
  compact (PrimeGaps.realWeil_of_RH _root_.riemannHypothesis) C

theorem improvement (p : 0<ε) :
    ∀ᶠ c : ℝ in atTop,∀ᶠ x : ℝ in atTop,
    |(∑m∈(Finset.Icc ⌈x⌉₊ ⌊x+c*√x*(log x)^2⌋₊).filter (fun m => ¬m.Prime ∧ 1< m),
      (m.minFac:ℝ)/m)-4*c|≤ε*√c :=
  vanishing (PrimeGaps.realWeil_of_RH _root_.riemannHypothesis) p

#print axioms logarithmic
#print axioms improvement
end LocalLegendre.RunAkkeshi
