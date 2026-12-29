import RunNorikuraKogenResult
noncomputable section
namespace LocalLegendre.RunKurobegoro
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


def left (x : ℝ) := ⌈x⌉₊-1
def right (x H : ℝ) := ⌊x+H⌋₊
def closed (x H : ℝ) :=
  ∑m∈(Finset.Icc ⌈x⌉₊ ⌊x+H⌋₊).filter (fun m => ¬m.Prime ∧ 1< m),(m.minFac:ℝ)/m

theorem edges (p : 1≤ x) (v : 0≤H) :
    x≤(left x:ℝ)+1 ∧ (right x H:ℝ)≤ x+H ∧
    |len (left x) (right x H)-H|≤1 ∧ closed x H=amount (left x) (right x H) := by
  have z := Nat.le_ceil x
  have c : 1≤⌈x⌉₊ := Nat.cast_one (R:=ℝ) |>.le.trans (p.trans z) |> Nat.cast_le.mp
  have s : (left x:ℝ)+1=⌈x⌉₊ := by unfold left;rw [Nat.cast_sub c];push_cast;ring
  have k : (right x H:ℝ)≤ x+H := Nat.floor_le (by linarith)
  refine ⟨by linarith only [z,s],k,?_,?_⟩
  · have i : x+H<(right x H:ℝ)+1 := Nat.lt_floor_add_one _
    rw [len,abs_le]
    constructor <;> linarith only [s,i,z,k,Nat.ceil_lt_add_one (show 0≤ x by linarith)]
  have r : Finset.Icc ⌈x⌉₊ ⌊x+H⌋₊=Ioc (left x) (right x H) := by
    ext j
    simp only [mem_Icc,mem_Ioc,left,right]
    omega
  rw [closed,r];rfl

#print axioms edges
end LocalLegendre.RunKurobegoro
