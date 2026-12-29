import RunSounkyoResult
import RunUtonaiResult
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


def kernel (t : ℝ) := 1/t^2
def total (n : ℕ) (x y : ℝ) := log n*∑q∈tags n x y,density n q

theorem evaluate (p : 0< x) (l : x≤ y) :
    (∫t in x..y,kernel t)=1/x-1/y := by
  have h : (0:ℝ)∉Set.uIcc x y := by
    rw [Set.uIcc_of_le l];exact fun j => p.not_ge j.1
  have m : kernel=fun t : ℝ => t^(-2:ℤ) := by
    ext t
    simp [kernel,zpow_neg,one_div]
  rw [m,integral_zpow (Or.inr ⟨by norm_num,h⟩)]
  norm_num [one_div]
  ring

theorem model (p : 0< n) (x y : ℝ) :
    total n x y=n*sample n kernel x y := by
  have e (q : ℕ) (_ : q∈tags n x y) : density n q=kernel (loc n q) := by
    rw [density,kernel,loc,div_pow,one_div,inv_div]
  rw [total,sample,step,sum_congr rfl e,←mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem approx (g : ready n 1 L δ) (p : 1≤ x) (l : x≤ y) (u : y≤L)
    (d : 0<δ) :
    |total n x y-n*(1/x-1/y)|≤3*δ*n := by
  have z : 0< x := zero_lt_one.trans_le p
  have h : ContinuousOn kernel (Set.Icc x y) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t k => pow_ne_zero 2
      (z.trans_le k.1).ne')
  have t : AntitoneOn kernel (Set.Icc x y) := by
    intro i a j _ e
    exact one_div_le_one_div_of_le (sq_pos_of_pos (z.trans_le a.1))
      (pow_le_pow_left₀ (z.le.trans a.1) e 2)
  have s := RunSounkyo.approximation g p l u h t (by unfold kernel;positivity)
  rw [evaluate z l] at s
  have k : kernel x≤1 := (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ p)).trans_eq (div_one _)
  rw [model g.1,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),mul_comm (3*δ)]
  apply mul_le_mul_of_nonneg_left (s.trans _) (Nat.cast_nonneg n)
  exact mul_le_of_le_one_right (by positivity) k

#print axioms evaluate
#print axioms model
#print axioms approx
end LocalLegendre.RunFurenko
