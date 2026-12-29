import RunNorikuraKogenScale
noncomputable section
namespace LocalLegendre.RunNorikuraKogen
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


theorem logs (g : Big G C δ N) (p : 0< n) (l : G≤(1+δ)*n) (r : (n:ℝ)≤(1+δ)*G) :
    1≤ log n ∧ log G≤(1+δ)*log n ∧ log n≤(1+δ)*log G := by
  have d := g.tol
  have a : 0<G := by linarith only [g.pos]
  have b := log_le_log a l
  have c := log_le_log (Nat.cast_pos.mpr p) r
  rw [log_mul (by positivity) (by positivity)] at b c
  have k := log_le_sub_one_of_pos (show 0<1+δ by positivity)
  have t : 1≤ log n := by linarith only [b,k,g.log,g.small]
  exact ⟨t,by linarith only [b,k,mul_le_mul_of_nonneg_left t d.le],
    by linarith only [c,k,mul_le_mul_of_nonneg_left g.log d.le,d]⟩

theorem slope (e : 0<δ) (s : δ≤1) (q : 0< y) (r : 0≤ log x)
    (l : x≤(1+δ)*y) (h : log x≤(1+δ)*log y) : rate x≤(1+7*δ)*rate y := by
  have j : (1+δ)^3≤1+7*δ := by
    linarith only [pow_le_of_le_one e.le s (by norm_num : (2:ℕ)≠0),
      pow_le_of_le_one e.le s (by norm_num : (3:ℕ)≠0)]
  have b := mul_le_mul l (pow_le_pow_left₀ r h 2) (sq_nonneg _) (by positivity)
  unfold rate
  linarith only [b,mul_le_mul_of_nonneg_right j (show 0≤ y*(log y)^2 by positivity)]

theorem compare (g : Big G C δ N) (p : 0< n) (l : G≤(1+δ)*n) (r : (n:ℝ)≤(1+δ)*G) :
    rate G≤(1+7*δ)*rate n ∧ rate n≤(1+7*δ)*rate G := by
  obtain ⟨_,u,v⟩ := logs g p l r
  have a : 0<G := by linarith only [g.pos]
  have y : 0≤ log G := by linarith only [g.log]
  exact ⟨slope g.tol g.small (by positivity) y l u,
    slope g.tol g.small a (log_natCast_nonneg _) r v⟩

#print axioms logs
#print axioms slope
#print axioms compare
end LocalLegendre.RunNorikuraKogen
