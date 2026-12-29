import RunNishiazumaSelect
noncomputable section
namespace LocalLegendre.RunNishiazuma
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (Fits band count scale first second length mass)

open RunTakaozan (pad sumPairs)

open RunAkitaKomagatake (stretch width Setup Close)


def Valid (n F d : ℕ) := ∀a b : ℕ,Fits n F (width F) d a b → Close n F d a b

def control (n F a b : ℕ) :=
  ((F:ℝ)-2)*n*((b:ℝ)-a)≤(F+1:ℝ)*sumPairs n (2*F) a b ∧
  (F:ℝ)*sumPairs n F a b≤(F+1:ℝ)*n*((b:ℝ)-a)

theorem coefficient (v : Wide n F w) (q : 2*(stretch F:ℝ)*C*(log n)^2≤ w) :
    C*(log n)^2≤ step F w := by
  have p := v.base
  have j : 0< stretch F := by unfold stretch;positivity
  have r := (fraction v).2.2.2.1
  have u : (w:ℝ)+1≤2*(stretch F:ℝ)*step F w := by exact_mod_cast r
  apply le_of_mul_le_mul_left _ (show 0<2*(stretch F:ℝ) by positivity)
  linarith only [q,u]

theorem capacity (g : Range n w a b) (v : Wide n F w) (k : K≤ w) :
    K*(step F w)^2≤ n := by
  have r := (fraction v).2.1
  apply le_trans _ g.short
  rw [show w^3=w*w^2 by ring]
  exact Nat.mul_le_mul k (Nat.pow_le_pow_left r 2)

theorem conclude (g : Range n w a b) (v : Wide n F w) (j : Valid n F (step F w)) :
    control n F a b := by
  have h := limits g v
  obtain ⟨_,l,u⟩ := RunAkitaKomagatake.fit h
  exact ⟨RunAkitaKomagatake.lower h (j _ _ l),RunAkitaKomagatake.upper h (j _ _ u)⟩

#print axioms coefficient
#print axioms capacity
#print axioms conclude
end LocalLegendre.RunNishiazuma
