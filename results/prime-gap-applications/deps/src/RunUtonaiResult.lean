import RunUtonaiNatural
noncomputable section
namespace LocalLegendre.RunUtonai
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


def density (n q : ℕ) := (n:ℝ)^2/q^2

theorem rounding (l : n< q) (s : (b:ℝ)≤2*(n:ℝ)^2) :
    (b:ℝ)*q≤2*n*(q:ℝ)^2 := by
  have k : (n:ℝ)≤ q := by exact_mod_cast l.le
  linarith only [mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_left k (by positivity : 0≤(n:ℝ)*q)]

theorem over (l : n< q) (o : a≤ b) (s : b≤2*n^2) (v : (b:ℝ)≤(1+δ)*(n:ℝ)^2) :
    column n F a b q≤(1+δ)*((b:ℝ)-a)*density n q+2*n := by
  have p : 0< q := by omega
  have z := (abs_le.mp (RunYakushidake.floorCost (a:=a) (b:=b) le_rfl p)).2
  have e := mul_le_mul_of_nonneg_left (upperSum (n:=n) (F:=F) p o) (Nat.cast_nonneg (α:=ℝ) q)
  have w : 0≤(b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast o)
  rw [density,←mul_div_assoc,←sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) b),
    e,mul_le_mul_of_nonneg_right v w,rounding l (by exact_mod_cast s : (b:ℝ)≤2*(n:ℝ)^2)]

theorem under (l : n< q) (f : 0<F) (j : n^2≤ a) (o : a≤ b) (s : b≤2*n^2)
    (r : b≤ n*q) (t : q≤F*n) :
    ((b:ℝ)-a)*density n q-2*n≤ column n F a b q := by
  have p : 0< q := by omega
  have z := (abs_le.mp (RunYakushidake.floorCost (a:=a) (b:=b) le_rfl p)).1
  have e := mul_le_mul_of_nonneg_left (lowerSum f p j o r t) (Nat.cast_nonneg (α:=ℝ) q)
  have w : 0≤(b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast o)
  rw [density,←mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) a),
    e,mul_le_mul_of_nonneg_right (show (n:ℝ)^2≤ a by exact_mod_cast j) w,
    rounding l (by exact_mod_cast o.trans s : (a:ℝ)≤2*(n:ℝ)^2)]

#print axioms rounding
#print axioms over
#print axioms under
end LocalLegendre.RunUtonai
