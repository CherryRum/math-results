import RunNikkoshiraneResult
noncomputable section
namespace LocalLegendre.RunTakamatsudake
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


def len (a b : ℕ) := (b:ℝ)-a
def measure (n a b : ℕ) := n*amount a b*(log n)^2
def accurate (n a b : ℕ) (ε : ℝ) := |measure n a b-len a b|≤ε*len a b

theorem geometry (g : Range n w a b) (v : 4≤ w) (p : 4*F≤ w) :
    (w:ℝ)*n≤ len a b ∧ ((F:ℝ)+1)*b≤(F+3:ℝ)*(n:ℝ)^2 := by
  have h : 2*(F+1)≤ w := by omega
  have s : w^2≤ n := (Nat.pow_le_pow_right (by omega : 0< w) (by norm_num : 2≤3)).trans g.short
  have t : (F+1)*b≤(F+3)*n^2 := by
    linarith only [Nat.mul_le_mul_left (F+1) (RunNikkoshirane.endBound g v).1,
      Nat.mul_le_mul_right (w*n) h,Nat.mul_le_mul_right n s,Nat.zero_le (n^2)]
  exact ⟨le_sub_iff_add_le'.mpr (by exact_mod_cast g.low),by exact_mod_cast t⟩

theorem lower (g : Range n w a b) (v : 4≤ w) (p : 4*F≤ w) (t : control n F a b) :
    (F:ℝ)*(len a b-measure n a b)≤5*len a b := by
  have y : 0<(n:ℝ) := Nat.cast_pos.mpr (RunNishiazuma.ample g v).1
  obtain ⟨u,x⟩ := geometry g v p
  have l : 0≤ len a b := le_trans (by positivity) u
  have e : 0≤ amount a b := by
    unfold amount total
    exact sum_nonneg fun _ _ => by unfold unit;positivity
  have r : ((F:ℝ)-2)*len a b≤(F+3:ℝ)*measure n a b := by
    apply le_of_mul_le_mul_left _ y
    unfold measure len
    linarith only [t.1,mul_le_mul_of_nonneg_left
      (RunNantaisan.base g.start b (2*F)) (show 0≤(F:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right x (show 0≤ amount a b*(log n)^2 by positivity)]
  by_cases b₁ : measure n a b≤ len a b
  · linarith only [r,b₁]
  linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge b₁) (Nat.cast_nonneg (α:=ℝ) F),l]

#print axioms geometry
#print axioms lower
end LocalLegendre.RunTakamatsudake
