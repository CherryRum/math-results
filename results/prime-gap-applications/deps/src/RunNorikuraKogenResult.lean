import RunNorikuraKogenSize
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

open RunTakamatsudake (accurate len)
variable {G : ℝ}


def Windows (C δ : ℝ) (N : ℕ) :=
  ∀n : ℕ,N≤ n → ∀w a b : ℕ,C*(log n)^2≤ w → Range n w a b → accurate n a b δ

theorem adjust (d : 0<δ) (e : δ≤1) (u : 0≤L)
    (p : x≤(1+7*δ)*y) (q : y≤(1+7*δ)*x) (t : |y-L|≤δ*L) :
    |x-L|≤15*δ*L := by
  have v := (abs_le.mp t).1
  have r := (abs_le.mp t).2
  have i := mul_le_mul_of_nonneg_left r (show 0≤1+7*δ by positivity)
  have j := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right d.le e) u
  refine abs_le.mpr ⟨?_,by linarith only [p,i,j]⟩
  apply le_of_mul_le_mul_left _ (show 0<1+7*δ by positivity)
  linarith only [v,q,show 0≤δ*L by positivity,show 0≤δ^2*L by positivity]

theorem one (g : Big G C δ N) (t : Windows C δ N)
    (p : G^2≤(a:ℝ)+1) (q : (a:ℝ)≤(1+δ)*G^2)
    (u : a+chunk C G≤ b) (v : b≤ a+2*chunk C G) :
    |rate G*amount a b-len a b|≤15*δ*len a b := by
  obtain ⟨j,w,s,h⟩ := size g p q u v
  obtain ⟨_,y,l,r⟩ := locate g p q
  obtain ⟨k,f⟩ := compare g y l r
  have z : 0≤ amount a b := by
    unfold amount total
    exact sum_nonneg fun _ _ => by unfold unit;positivity
  have i := t a.sqrt j w a b s h
  rw [accurate,show RunTakamatsudake.measure a.sqrt a b=rate a.sqrt*amount a b by unfold rate RunTakamatsudake.measure;ring] at i
  apply adjust g.tol g.small (sub_nonneg.mpr (Nat.cast_le.mpr (by omega : a≤ b))) _ _ i
  · linarith only [mul_le_mul_of_nonneg_right k z]
  linarith only [mul_le_mul_of_nonneg_right f z]

#print axioms adjust
#print axioms one
end LocalLegendre.RunNorikuraKogen
