import RunSatsumaiwojimaBlock
noncomputable section
namespace LocalLegendre.RunSatsumaiwojima
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z w : ℕ}
open BlockTrace.HalfHaar.Dilation.SquareTail.Panel (allPrimePairs mem_physical Lattice all_prime_panel_saving)

def unitMass (x : ℕ) : ℝ := x.minFac/(x:ℝ)
def mass (P : Finset ℕ) := ∑x∈P,unitMass x

theorem pos (x : ℕ) : 0≤ unitMass x := by unfold unitMass;positivity

theorem mono (h : P⊆Q) : mass P≤ mass Q :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => pos x

theorem unitLe (s : 2≤ n) (h : x∈rest n) : (n:ℝ)^2*unitMass x≤ x.minFac := by
  have l : (n:ℝ)^2≤ x := by exact_mod_cast (locate h s).1
  have f : 0<(x:ℝ) := (show (0:ℝ)<(n:ℝ)^2 by positivity).trans_le l
  calc
    _ ≤ x*unitMass x := mul_le_mul_of_nonneg_right l (pos _)
    _ = _ := by rw [unitMass,mul_div_cancel₀ _ f.ne']

theorem scaled (s : 2≤ n) (h : P⊆rest n) : (n:ℝ)^2*mass P≤ raw P := by
  rw [mass,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ t => unitLe s (h t)

theorem estimate (g : good n) (h : t≤ n) :
    mass (heavy n t)*(Real.log n)^2≤15000*t/n := by
  have e : 0<(n:ℝ) := by exact_mod_cast (show 0< n by have := g.1;omega)
  have j := scaled (P:=heavy n t) g.1 (Finset.filter_subset _ _)
  have i := (mul_le_mul_of_nonneg_right j (sq_nonneg (Real.log n))).trans (block g h)
  rw [le_div_iff₀ e]
  apply le_of_mul_le_mul_left _ e
  linarith only [i]

theorem uniform : ∀ᶠ n in atTop, ∀t : ℕ,t≤ n →
    mass (heavy n t)*(Real.log n)^2≤15000*t/n := by
  filter_upwards [eventuallyGood] with n g t h
  exact estimate g h

#print axioms pos
#print axioms mono
#print axioms unitLe
#print axioms scaled
#print axioms estimate
#print axioms uniform
end LocalLegendre.RunSatsumaiwojima
