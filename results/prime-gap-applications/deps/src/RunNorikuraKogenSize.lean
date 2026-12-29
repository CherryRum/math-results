import RunNorikuraKogenRate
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


theorem limits (g : Big G C δ N) (p : 0< n) (l : G≤(1+δ)*n) (r : (n:ℝ)≤(1+δ)*G)
    (low : (w:ℝ)*n≤34*C*rate G) (high : 16*C*rate G<((w:ℝ)+1)*n) :
    C*(log n)^2≤ w ∧ w^3≤ n := by
  have s := g.small
  have c : 0<C := by linarith only [g.cost]
  have x : 0<G := by linarith only [g.pos]
  have y : 0<(n:ℝ) := Nat.cast_pos.mpr p
  have v : (n:ℝ)≤2*G := by linarith only [r,mul_le_mul_of_nonneg_right s x.le]
  have u : G≤2*(n:ℝ) := by linarith only [l,mul_le_mul_of_nonneg_right s y.le]
  have j : log n≤2*log G := by
    linarith only [(logs g p l r).2.2,mul_le_mul_of_nonneg_right s
      (show 0≤ log G by linarith only [g.log])]
  have i := pow_le_pow_left₀ (log_natCast_nonneg n) j 2
  unfold rate at low high
  have t : 8*C*(log G)^2<(w:ℝ)+1 := by
    apply lt_of_mul_lt_mul_right _ x.le
    linarith only [high,mul_le_mul_of_nonneg_left v (show 0≤(w:ℝ)+1 by positivity)]
  have k : (w:ℝ)≤68*C*(log G)^2 := by
    apply le_of_mul_le_mul_right _ y
    linarith only [low,mul_le_mul_of_nonneg_left u (show 0≤C*(log G)^2 by positivity)]
  refine ⟨by linarith only [t,(width g).1,mul_le_mul_of_nonneg_left i c.le],?_⟩
  have z : (w:ℝ)^3≤ n := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg w) k 3,g.sixth,u]
  exact_mod_cast z

theorem size (g : Big G C δ N) (p : G^2≤(a:ℝ)+1) (q : (a:ℝ)≤(1+δ)*G^2)
    (u : a+chunk C G≤ b) (v : b≤ a+2*chunk C G) :
    N≤ a.sqrt ∧ ∃ w : ℕ,C*(log a.sqrt)^2≤ w ∧ Range a.sqrt w a b := by
  obtain ⟨t,y,l,r⟩ := locate g p q
  obtain ⟨_,_,_,i,j⟩ := width g
  let w := (b-a)/a.sqrt
  have low : a+w*a.sqrt≤ b := by have := Nat.div_mul_le_self (b-a) a.sqrt;unfold w;omega
  have high : b< a+(w+1)*a.sqrt := by
    have : b-a<(w+1)*a.sqrt := (Nat.div_lt_iff_lt_mul y).mp (Nat.lt_succ_self w)
    omega
  have f : (a:ℝ)+chunk C G≤ b := by exact_mod_cast u
  have h : (b:ℝ)≤ a+2*(chunk C G:ℝ) := by exact_mod_cast v
  obtain ⟨s,e⟩ := limits (w:=w) g y l r
    (by linarith only [h,j,show (a:ℝ)+w*(a.sqrt:ℝ)≤ b by exact_mod_cast low])
    (by linarith only [f,i,show (b:ℝ)< a+((w:ℝ)+1)*a.sqrt by exact_mod_cast high])
  refine ⟨t,w,s,?_,?_,low,high,e⟩
  · rw [sq];exact Nat.sqrt_le _
  exact (Nat.lt_succ_sqrt' a).le

#print axioms limits
#print axioms size
end LocalLegendre.RunNorikuraKogen
