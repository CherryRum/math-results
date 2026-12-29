import RunUtoroResult
import RunShibetsuResult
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


def error (x c : ℝ) := |closed x (c*√x*(log x)^2)-4*c|
def cost (k : ℕ) := allowance (k+4)+2

theorem contained (g : Good G ((2:ℝ)^k)) (p : 1≤ c) (u : c≤(2:ℝ)^k) :
    Region (index G) (2^(k+4)) (left (G^2)) (right (G^2) (size G c)) := by
  obtain ⟨a,b,_,_⟩ := RunShibetsu.between g.start
  obtain ⟨l,r,_⟩ := RunShibetsu.length g p u
  have v : (left (G^2):ℝ)≤ right (G^2) (size G c) := by
    have t : 0≤ rate (index G) := by unfold rate;positivity
    unfold len at l
    linarith only [t,l]
  refine ⟨a,b.le,by exact_mod_cast v,?_⟩
  push_cast
  rw [pow_add]
  unfold len rate at r
  linarith only [r]

theorem rows (hr : RealWeil) (k : ℕ) : ∀ᶠ G : ℝ in atTop,
    ∀c : ℝ,1≤ c → c≤(2:ℝ)^k → |closed (G^2) (size G c)-4*c|≤ cost k := by
  have v : 4≤(2:ℕ)^(k+4) := by
    rw [pow_add];have := Nat.one_le_pow k 2 (by decide);norm_num;omega
  filter_upwards [RunShibetsu.eventuallyGood ((2:ℝ)^k),
    RunShibetsu.grow.eventually (RunUtoro.uniform hr v)] with G g h c p u
  obtain ⟨l,_,r⟩ := RunShibetsu.length g p u
  have q := h _ _ (contained g p u) (by unfold rate len at l;linarith only [l])
  rw [(RunShibetsu.measure g p u).1,cost]
  exact (abs_sub_le _ _ _).trans (add_le_add q r)

#print axioms contained
#print axioms rows
end LocalLegendre.RunNotsuke
