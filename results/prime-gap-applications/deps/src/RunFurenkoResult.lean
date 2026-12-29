import RunFurenkoIntegral
noncomputable section
namespace LocalLegendre.RunFurenko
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


structure Grid (n F : ℕ) : Prop where
  large : 2≤F
  mass : ready n 1 (F+1) (1/F)
  short : 6*(F:ℝ)≤(log n)^2

theorem arrange (g : Grid n F) :
    0<(F:ℝ) ∧ 0<(1/(F:ℝ)) ∧ 1/(F:ℝ)≤1 ∧ 1+1/(F:ℝ)≤F := by
  have a : (2:ℝ)≤F := by exact_mod_cast g.large
  have v := (one_div_le_one_div_of_le zero_lt_one (by linarith only [a] : (1:ℝ)≤F)).trans_eq (div_one _)
  exact ⟨by linarith only [a],by positivity,v,by linarith only [v,a]⟩

theorem limit (d : 2≤F) : ∀ᶠ n : ℕ in atTop,Grid n F := by
  have v := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h : 0<F := by omega
  filter_upwards [RunSounkyo.uniform zero_lt_one (by positivity : 0<(F:ℝ)+1)
    (by positivity : 0<1/(F:ℝ)),
    ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp v).eventually_ge_atTop (6*(F:ℝ))]
    with n a b
  exact ⟨d,a,b⟩

theorem cap (g : Grid n F) (p : 1≤ x) (l : x≤ y) (u : y≤(F:ℝ)+1) :
    log n*(tags n x y).card*(2*n)≤(n:ℝ)^2*(log n)^2 := by
  have b : 0<(n:ℝ) := by exact_mod_cast g.mass.1
  have d := RunSounkyo.size g.mass p l u
  rw [step,div_mul_eq_mul_div,div_le_iff₀ b] at d
  have a : (2:ℝ)≤F := by exact_mod_cast g.large
  have e : y-x+2*(1/F)≤3*(F:ℝ) := by linarith only [p,u,a,(arrange g).2.2.1]
  linarith only [mul_le_mul_of_nonneg_right d b.le,mul_le_mul_of_nonneg_right e (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right g.short (sq_nonneg (n:ℝ))]

theorem upper (g : Grid n F) : total n 1 (F+1)≤(1+3*(1/F))*n := by
  obtain ⟨a,b,_⟩ := arrange g
  have t := (abs_le.mp (approx g.mass le_rfl (by linarith only [a]) le_rfl b)).2
  rw [div_one] at t
  linarith only [t,(by positivity : 0≤(n:ℝ)*(1/(F+1)))]

theorem lower (g : Grid n F) : (1-5*(1/F))*n≤ total n (1+1/F) F := by
  obtain ⟨a,b,_,v⟩ := arrange g
  have t := (abs_le.mp (approx g.mass (by linarith only [b]) v (by linarith) b)).1
  have r : 1-1/(F:ℝ)≤1/(1+1/F) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (1/(F:ℝ))]
  linarith only [t,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) n)]

#print axioms arrange
#print axioms limit
#print axioms cap
#print axioms upper
#print axioms lower
end LocalLegendre.RunFurenko
