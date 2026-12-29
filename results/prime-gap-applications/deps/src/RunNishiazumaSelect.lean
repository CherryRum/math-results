import RunAkitaKomagatakeResult
noncomputable section
namespace LocalLegendre.RunNishiazuma
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (Fits band count scale first second length mass)

open RunTakaozan (pad sumPairs)

open RunAkitaKomagatake (stretch width Setup Close)


structure Range (n w a b : ℕ) : Prop where
  start : n^2≤ a
  stop : a≤(n+1)^2
  low : a+w*n≤ b
  high : b< a+(w+1)*n
  short : w^3≤ n

structure Wide (n F w : ℕ) : Prop where
  base : 2≤F
  size : 4≤ w
  lower : stretch F≤ w
  price : scale F (width F)≤ w
  logs : (log n)^2≤ w

def step (F w : ℕ) := w/stretch F

theorem fraction (v : Wide n F w) :
    0< step F w ∧ step F w≤ w ∧ stretch F*step F w≤ w ∧
    w+1≤2*stretch F*step F w ∧ 2*F*step F w≤ w ∧ 2*F^2*step F w≤ w := by
  have p := v.base
  have e : 0< stretch F := by unfold stretch;positivity
  have j : 0< step F w := Nat.div_pos v.lower e
  have t : stretch F*step F w≤ w := Nat.mul_div_le _ _
  have r : w<(step F w+1)*stretch F := (Nat.div_lt_iff_lt_mul e).mp (Nat.lt_succ_self _)
  have s : stretch F≤ step F w*stretch F := Nat.le_mul_of_pos_left _ j
  have a : 2*F^2≤ stretch F := by unfold stretch;omega
  have b : 2*F≤2*F^2 := by nlinarith
  exact ⟨j,Nat.div_le_self _ _,t,by linarith only [r,s],
    (Nat.mul_le_mul_right _ (b.trans a)).trans t,(Nat.mul_le_mul_right _ a).trans t⟩

theorem ample (g : Range n w a b) (t : 4≤ w) :
    0< n ∧ 6*w≤ n ∧ w≤ n := by
  have i : 6≤ w^2 := by nlinarith
  have y : 6*w≤ n := by linarith only [Nat.mul_le_mul_right w i,g.short]
  omega

theorem limits (g : Range n w a b) (v : Wide n F w) :
    Setup n F (step F w) a b := by
  obtain ⟨j,l,t,r,h,e⟩ := fraction v
  obtain ⟨p,m,u⟩ := ample g v.size
  have y := v.size
  have c : (scale F (width F)*step F w:ℝ)*(log n)^2≤(n:ℝ) := by
    apply le_trans (b:=((w:ℝ)*(w:ℝ))*(w:ℝ))
    · gcongr
      · exact v.price
      · exact v.logs
    exact_mod_cast (by simpa only [pow_succ,pow_zero,one_mul] using g.short : w*w*w≤ n)
  refine ⟨p,v.base,j,g.start,?_,?_,e.trans u,?_,by push_cast;exact c⟩
  · linarith only [g.low,Nat.mul_le_mul_right n t]
  · linarith only [g.high,Nat.mul_le_mul_right n r]
  · unfold pad
    linarith only [g.high,g.stop,Nat.mul_le_mul_right n h,Nat.mul_le_mul_right n m,
      Nat.mul_le_mul_right n y,p]

#print axioms fraction
#print axioms ample
#print axioms limits
end LocalLegendre.RunNishiazuma
