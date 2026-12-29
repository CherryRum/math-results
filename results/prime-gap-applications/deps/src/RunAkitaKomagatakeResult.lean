import RunAkitaKomagatakeSetup
noncomputable section
namespace LocalLegendre.RunAkitaKomagatake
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


theorem excess (g : Setup n F d a b) :
    (F:ℝ)*((n:ℝ)*(pad n F d:ℕ)+(2:ℝ)*(n:ℝ)^2*d)≤ n*((b:ℝ)-a) := by
  have p : 1≤(F:ℝ) := by exact_mod_cast (show 1≤F by have := g.cut;omega)
  have e := mul_le_mul_of_nonneg_left (bounds g).2.2 (Nat.cast_nonneg (α:=ℝ) n)
  unfold pad
  push_cast
  linarith only [e,mul_le_mul_of_nonneg_right p
    (show 0≤(F:ℝ)*n^2*d by positivity),show 0≤(F:ℝ)^2*n^2*d by positivity]

theorem upper (g : Setup n F d a b) (c : Close n F d a (b+pad n F d)) :
    (F:ℝ)*sumPairs n F a b≤(F+1:ℝ)*n*((b:ℝ)-a) := by
  have v := RunTakaozan.upper (fit g).1
  have h := (abs_le.mp c).2
  rw [Nat.cast_add] at h
  have t := Nat.cast_le (α:=ℝ) |>.mpr (RunYakushidake.size n F)
  have p := g.shift
  have r := (bounds g).1
  have i : sumPairs n F a b≤ n*((b:ℝ)-a)+(n:ℝ)*(pad n F d:ℕ)+2*(n:ℝ)^2*d := by
    apply le_of_mul_le_mul_left _ (show 0<(d:ℝ) by positivity)
    linarith only [v,h,
      mul_le_mul_of_nonneg_left g.loss (show 0≤(d:ℝ)^2*n by positivity),
      mul_le_mul_of_nonneg_right t (show 0≤(d:ℝ)*((b:ℝ)-a+pad n F d) by positivity)]
  linarith only [mul_le_mul_of_nonneg_left i (Nat.cast_nonneg (α:=ℝ) F),excess g]

theorem lower (g : Setup n F d a b) (c : Close n F d (a+pad n F d) b) :
    ((F:ℝ)-2)*n*((b:ℝ)-a)≤(F+1:ℝ)*sumPairs n (2*F) a b := by
  have f := (fit g).1
  have p : 0<(F:ℝ) := Nat.cast_pos.mpr f.cut
  have j : 2*(F:ℝ)*d≤(1/(F:ℝ))*n := by
    rw [one_div,←div_eq_inv_mul,le_div_iff₀ p]
    linarith only [show 2*(F:ℝ)^2*d≤ n by exact_mod_cast g.room]
  have v := RunTakaozan.lower f.cut f.room f.upper (by positivity) j a
  have h := (abs_le.mp c).1
  rw [Nat.cast_add] at h
  have t := Nat.cast_le (α:=ℝ) |>.mpr (RunYakushidake.size n F)
  have d₁ := g.shift
  have m : ((band n F).card:ℝ)*((b:ℝ)-a)-(n:ℝ)*(pad n F d:ℕ)-(n:ℝ)^2*d≤
      (1+1/(F:ℝ))*sumPairs n (2*F) a b := by
    apply le_of_mul_le_mul_left _ (show 0<(d:ℝ) by positivity)
    linarith only [v,h,mul_le_mul_of_nonneg_right t
      (show 0≤(d:ℝ)*pad n F d by positivity)]
  have i := mul_le_mul_of_nonneg_left m p.le
  rw [←mul_assoc,show (F:ℝ)*(1+1/F)=F+1 by field_simp] at i
  linarith only [i,excess g,mul_le_mul_of_nonneg_right (bandSize n F) (bounds g).1,
    show 0≤(F:ℝ)*n^2*d by positivity]

#print axioms excess
#print axioms upper
#print axioms lower
end LocalLegendre.RunAkitaKomagatake
