import RunTakamatsudakeLower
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


def rate (G : ℝ) := G*(log G)^2
def chunk (C G : ℝ) := ⌈16*C*rate G⌉₊

structure Big (G C δ : ℝ) (N : ℕ) : Prop where
  tol : 0<δ
  small : δ≤1
  cost : 1≤C
  pos : 2≤G
  start : 2*N≤G
  log : 2≤Real.log G
  gap : 2≤δ*G
  sixth : 2*(68*C)^3*(Real.log G)^6≤G

theorem eventuallyBig (N : ℕ) (v : 0<δ) (u : δ≤1) (c : 1≤C) :
    ∀ᶠ G : ℝ in atTop,Big G C δ N := by
  have r := Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero
  have p := zero_lt_one.trans_le c
  have t := r.eventually (ge_mem_nhds (show (0:ℝ)<1/(2*(68*C)^3) by positivity))
  filter_upwards [t,eventually_ge_atTop 2,eventually_ge_atTop (2*N:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 2,eventually_ge_atTop (2/δ)] with G i j l s y
  change (Real.log G)^6/(1*G+0)≤1/(2*(68*C)^3) at i
  rw [one_mul,add_zero,div_le_div_iff₀ (by linarith) (by positivity)] at i
  exact ⟨v,u,c,j,l,s,(div_le_iff₀' v).mp y,by linarith only [i]⟩

theorem width (g : Big G C δ N) :
    1≤C*(log G)^2 ∧ 1≤C*rate G ∧ 0< chunk C G ∧
    16*C*rate G≤(chunk C G:ℝ) ∧ (chunk C G:ℝ)≤17*C*rate G := by
  have l : 1≤log G := by linarith only [g.log]
  have p : 1≤C*(log G)^2 := one_le_mul_of_one_le_of_one_le g.cost (one_le_pow₀ l)
  have t : 1≤C*rate G := by
    unfold rate
    linarith only [one_le_mul_of_one_le_of_one_le (by linarith only [g.pos] : 1≤G) p]
  have y := Nat.le_ceil (16*C*rate G)
  exact ⟨p,t,Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [t] : 0<16*C*rate G) y),
    y,by unfold chunk;linarith only [Nat.ceil_lt_add_one (by linarith only [t] : 0≤16*C*rate G),t]⟩

theorem locate (g : Big G C δ N) (p : G^2≤(a:ℝ)+1) (q : (a:ℝ)≤(1+δ)*G^2) :
    N≤ a.sqrt ∧ 0< a.sqrt ∧ G≤(1+δ)*a.sqrt ∧ (a.sqrt:ℝ)≤(1+δ)*G := by
  have y := g.tol
  have t := g.pos
  have v : G≤(a.sqrt:ℝ)+1 := by
    have j : (a:ℝ)+1≤((a.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' a
    nlinarith only [p,j,Nat.cast_nonneg (α:=ℝ) a.sqrt]
  have k : G≤2*a.sqrt := by linarith
  have r := mul_le_mul_of_nonneg_left k y.le
  refine ⟨Nat.cast_le (α:=ℝ) |>.mp (by linarith only [k,g.start]),
    Nat.cast_pos (α:=ℝ) |>.mp (by linarith),by linarith only [r,g.gap,v],?_⟩
  have h : (a.sqrt:ℝ)^2≤ a := by exact_mod_cast (show a.sqrt^2≤ a by rw [sq];exact Nat.sqrt_le _)
  nlinarith only [h,q,show 0≤(δ+δ^2)*G^2 by positivity,show 0≤(1+δ)*G by positivity,
    Nat.cast_nonneg (α:=ℝ) a.sqrt]

#print axioms eventuallyBig
#print axioms width
#print axioms locate
end LocalLegendre.RunNorikuraKogen
