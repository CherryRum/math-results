import RunNikkoshiraneLarge
noncomputable section
namespace LocalLegendre.RunNikkoshirane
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


theorem subadd (P Q : Finset ℕ) : total (P∪Q)≤ total P+total Q := by
  have t : total (P∪Q)+total (P∩Q)=total P+total Q := sum_union_inter
  have b : 0≤ total (P∩Q) := sum_nonneg fun _ _ => by unfold unit;positivity
  linarith only [t,b]

theorem reduce (g : Range n w a b) (v : 4≤ w) (p : 0<F) (z : 2*F^3≤ n)
    (i : 4*F≤ w) (t : (log n)^2≤ w) :
    (F:ℝ)*amount a b*(log n)^2≤
      F*total (central n F a b)*(log n)^2+F*total (low n F a b)*(log n)^2+w := by
  have b : amount a b≤ total (central n F a b)+total (low n F a b)+total (high n a b) := by
    apply le_trans (b:=total (central n F a b∪low n F a b∪high n a b))
    · exact sum_le_sum_of_subset_of_nonneg (cover g v p z) fun _ _ _ => by unfold unit;positivity
    exact (subadd _ _).trans (add_le_add (subadd _ _) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left b (show 0≤(F:ℝ)*(log n)^2 by positivity),upper g v i t]

#print axioms subadd
#print axioms reduce
end LocalLegendre.RunNikkoshirane
