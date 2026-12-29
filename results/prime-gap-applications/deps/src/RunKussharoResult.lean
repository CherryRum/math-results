import RunKussharoEnergy
noncomputable section
namespace LocalLegendre.RunKussharo
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (band count first second length mass Fits scale)
variable {G Z : ℕ → ℝ}

open RunSaroma (fluct centered meanLine raw inner rightEnd leftEnd floorLoss discrepancy jump interior)

open RunAbashiri (mixed unitCost Frame)


theorem telescope (Z : ℕ → ℝ) (l : ∀j,d≤ j → j< d*2^k →
    |2*Z j-Z (2*j)|≤(2*C+5)*unitCost n j)
    (e : |Z (d*2^k)|≤C*unitCost n (d*2^k)) :
    |Z d|≤(C+(C+2.5)*k)*unitCost n d := by
  induction k generalizing d with
  | zero => simpa using e
  | succ k ih =>
    by_cases p : d=0
    · subst d
      simpa [unitCost] using e
    have y : d*2^(k+1)=2*d*2^k := by rw [pow_succ];ring
    rw [y] at l e
    have u := ih (d:=2*d) (fun j t h => l j (by omega) h) e
    have b := l d le_rfl (by have := Nat.le_mul_of_pos_right (2*d) (by positivity : 0<2^k);omega)
    have v := (abs_sub_abs_le_abs_sub (2*Z d) (Z (2*d))).trans b
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at v
    unfold unitCost at u v ⊢
    push_cast at u ⊢
    linarith only [u,v]

theorem transfer (p : 0< n) (g : Frame n F M a b)
    (s : (↑(d*2^k:ℕ):ℝ)*M*log n≤ n)
    (l : ∀j,d≤ j → j≤ d*2^k → low n F j C)
    (a₁ : ∀j,d≤ j → j< d*2^k → high n F j a C)
    (b₁ : ∀j,d≤ j → j< d*2^k → high n F j b C)
    (e : finalCost n F (d*2^k) a b C) :
    |mass n F d a b-(d:ℝ)*meanLine n F a b|≤(C+(C+2.5)*k)*unitCost n d := by
  have h : d≤ d*2^k := Nat.le_mul_of_pos_right _ (by positivity)
  refine telescope (fun j => centered n F j a b) ?_ (endLayer p (l _ h le_rfl) e)
  intro j u t
  have v := l _ u t.le
  exact RunAbashiri.transfer g (le_trans (by gcongr) s)
    (oscillation p v (a₁ j u t)) (oscillation p v (b₁ j u t))

#print axioms telescope
#print axioms transfer
end LocalLegendre.RunKussharo
