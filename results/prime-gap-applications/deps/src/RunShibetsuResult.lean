import RunShibetsuRoot
noncomputable section
namespace LocalLegendre.RunShibetsu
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

open RunNorikuraKogen (Big chunk rate Windows)


open RunKurobegoro (closed left right)
variable {c : ℝ}


structure Good (G C : ℝ) : Prop where
  start : 1≤G
  pos : 1≤(index G:ℝ)
  tall : 1≤ log (index G)
  large : 28*C≤ index G

theorem eventuallyGood (C : ℝ) : ∀ᶠ G : ℝ in atTop,Good G C := by
  have u := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  filter_upwards [eventually_ge_atTop 1,u.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp u).eventually_ge_atTop 1,u.eventually_ge_atTop (28*C)]
    with G a b h m
  exact ⟨a,b,h,m⟩

theorem measure (g : Good G C) (l : 1≤ c) (u : c≤C) :
    closed (G^2) (size G c)=amount (left (G^2)) (right (G^2) (size G c)) ∧
    (4*c-1)*rate (index G)≤ len (left (G^2)) (right (G^2) (size G c)) ∧
    len (left (G^2)) (right (G^2) (size G c))≤(4*c+2)*rate (index G) := by
  obtain ⟨_,_,p,q⟩ := between g.start
  obtain ⟨a,b,v⟩ := compare g.pos g.tall p q
  have h : 0≤4*c := by linarith only [l]
  have z : 0≤ size G c := mul_nonneg h (by linarith only [a,b])
  obtain ⟨_,_,i,j⟩ := RunKurobegoro.edges (one_le_pow₀ g.start) z
  have t : 28*c≤ index G := by linarith only [g.large,u]
  have s : 28*c*(log (index G))^2≤ rate (index G) :=
    mul_le_mul_of_nonneg_right t (sq_nonneg _)
  obtain ⟨x,y⟩ := abs_le.mp i
  unfold size at x y ⊢
  exact ⟨j,by linarith only [x,a,mul_le_mul_of_nonneg_left b h],
    by linarith only [y,a,s,mul_le_mul_of_nonneg_left v h]⟩

theorem length (g : Good G C) (l : 1≤ c) (u : c≤C) :
    let n := index G
    let a := left (G^2)
    let b := right (G^2) (size G c)
    2*rate n≤ len a b ∧ 2*len a b≤16*C*rate n ∧ |len a b/rate n-4*c|≤2 := by
  obtain ⟨_,_,p,q⟩ := between g.start
  obtain ⟨v,_,_⟩ := compare g.pos g.tall p q
  obtain ⟨_,a,b⟩ := measure g l u
  have y := zero_lt_one.trans_le v
  dsimp only
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ y,div_le_iff₀ y]
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith only [l]) y.le).trans a
  constructor
  · linarith only [b,mul_le_mul_of_nonneg_right (by linarith only [l,u] : 2*(4*c+2)≤16*C) y.le]
  constructor <;> linarith only [a,b,y]

#print axioms eventuallyGood
#print axioms measure
#print axioms length
end LocalLegendre.RunShibetsu
