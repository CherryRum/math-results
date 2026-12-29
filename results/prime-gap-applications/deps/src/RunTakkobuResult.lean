import RunTakkobuSum
noncomputable section
namespace LocalLegendre.RunTakkobu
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

open RunSaroma (meanLine raw)
variable {V₁ : Finset ℕ}

open RunSounkyo (step tags loc ready sample)
open RunUtonai (row cols column density)

open RunFurenko (Grid arrange total)


theorem bounded (g : Grid n F) (s : Bounds n F a b) :
    |meanLine n F a b-n*((b:ℝ)-a)|≤8*(n:ℝ)^2*(log n)^2 := by
  obtain ⟨p,e,v,_⟩ := arrange g
  have q : 0≤(b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast s.order)
  have z : 1+3*(1/(F:ℝ))≤4 := by linarith only [v]
  have y : (1+1/(F:ℝ))*(1+3*(1/F))≤1+7*(1/F) := by
    linarith only [mul_le_mul_of_nonneg_left z e.le]
  have t := (upperEstimate g s).trans (add_le_add
    (mul_le_mul_of_nonneg_left (RunFurenko.upper g) (by positivity)) le_rfl)
  have m := mul_le_mul_of_nonneg_left (RunFurenko.lower g) q
  have j : (1/(F:ℝ))*((b:ℝ)-a)*n≤(n:ℝ)^2*(log n)^2 := by
    have k := mul_le_mul_of_nonneg_left s.span
      (by positivity : 0≤(1/(F:ℝ))*n)
    exact le_trans (le_of_eq (by ring)) (k.trans_eq (by field_simp))
  have x := mul_le_mul_of_nonneg_right y
    (mul_nonneg q (Nat.cast_nonneg (α:=ℝ) n))
  rw [abs_le]
  constructor <;> linarith only [t,m,j,x,under g s,show 0≤(n:ℝ)^2*(log n)^2 by positivity]

theorem uniform (d : 2≤F) :
    ∀ᶠ n : ℕ in atTop,∀a b : ℕ,Bounds n F a b →
    |meanLine n F a b-n*((b:ℝ)-a)|≤8*(n:ℝ)^2*(log n)^2 := by
  filter_upwards [RunFurenko.limit d] with n g a b s
  exact bounded g s

#print axioms bounded
#print axioms uniform
end LocalLegendre.RunTakkobu
