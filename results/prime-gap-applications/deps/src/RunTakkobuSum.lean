import RunTakkobuDomain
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


theorem upperEstimate (g : Grid n F) (s : Bounds n F a b) :
    meanLine n F a b≤(1+1/F)*((b:ℝ)-a)*total n 1 (F+1)+(n:ℝ)^2*(log n)^2 := by
  have h (q) (j : q∈tags n 1 (F+1)) :
      column n F a b q≤(1+1/F)*((b:ℝ)-a)*density n q+2*n := by
    have p := g.mass.1
    have y := ((RunSounkyo.mem p).mp j).2.1
    rw [loc,lt_div_iff₀ (by positivity),one_mul] at y
    exact RunUtonai.over (by exact_mod_cast y) s.order s.upper s.near
  have v := sum_le_sum h
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at v
  have k := RunFurenko.cap g le_rfl (by have := (arrange g).1;linarith) le_rfl
  apply le_trans (RunUtonai.upper (fun _ j => cover g s j))
  unfold total
  linarith only [mul_le_mul_of_nonneg_left v (log_natCast_nonneg n),k]

theorem under (g : Grid n F) (s : Bounds n F a b) :
    ((b:ℝ)-a)*total n (1+1/F) F-(n:ℝ)^2*(log n)^2≤ meanLine n F a b := by
  have h (q) (j : q∈tags n (1+1/F) F) :
      ((b:ℝ)-a)*density n q-2*n≤ column n F a b q := by
    obtain ⟨p,x,y⟩ := included g s j
    have := g.large
    exact RunUtonai.under p (by omega) s.lower s.order s.upper x y
  have v := sum_le_sum h
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at v
  obtain ⟨_,p,_,l⟩ := arrange g
  have k := RunFurenko.cap g (by linarith only [p]) l (by linarith)
  have r := RunUtonai.lower n F a b (V₁:=tags n (1+1/F) F)
    (fun q h => ((RunSounkyo.mem g.mass.1).mp h).1)
  unfold total
  linarith only [mul_le_mul_of_nonneg_left v (log_natCast_nonneg n),k,r]

#print axioms upperEstimate
#print axioms under
end LocalLegendre.RunTakkobu
