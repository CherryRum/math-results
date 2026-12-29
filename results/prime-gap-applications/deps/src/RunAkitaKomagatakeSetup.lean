import RunTakaozanResult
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


def stretch (F : ℕ) := 8*F^2
def width (F : ℕ) := 3*stretch F

structure Setup (n F d a b : ℕ) : Prop where
  pos : 0< n
  cut : 2≤F
  shift : 0< d
  left : n^2≤ a
  minGap : a+stretch F*n*d≤ b
  maxGap : b≤ a+2*stretch F*n*d
  room : 2*F^2*d≤ n
  space : b+pad n F d≤2*n^2
  loss : ((scale F (width F)*d:ℕ):ℝ)*(log n)^2≤ n

def Close (n F d a b : ℕ) :=
  |mass n F d a b-(band n F).card*(d*((b:ℝ)-a))|≤(n:ℝ)^2*(d:ℝ)^2

theorem fit (g : Setup n F d a b) :
    Fits n F (width F) d a b ∧ Fits n F (width F) d (a+pad n F d) b ∧
    Fits n F (width F) d a (b+pad n F d) := by
  have p : 0<F := by have := g.cut;omega
  have r : 2*F*d≤ n := by
    linarith only [g.room,Nat.mul_le_mul_right (2*d) (Nat.le_mul_of_pos_left F p)]
  have c : 2*F≤ stretch F := by unfold stretch;nlinarith only [p]
  have e : pad n F d≤ stretch F*n*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c)
  have u := g.space
  have l := g.minGap
  have v : b+pad n F d≤ a+width F*n*d := by
    unfold width
    linarith only [g.maxGap,e]
  have m := g.left
  exact ⟨⟨g.pos,p,g.shift,r,m,by omega,by omega,by omega⟩,
    ⟨g.pos,p,g.shift,r,by omega,by omega,by omega,by omega⟩,
    ⟨g.pos,p,g.shift,r,m,by omega,u,by omega⟩⟩

theorem bounds (g : Setup n F d a b) :
    0≤(b:ℝ)-a ∧ ((pad n F d:ℕ):ℝ)≤(b:ℝ)-a ∧
    8*(F:ℝ)^2*n*d≤(b:ℝ)-a := by
  obtain ⟨i,j,_⟩ := fit g
  have r := g.minGap
  unfold stretch at r
  exact ⟨sub_nonneg.mpr (Nat.cast_le.mpr i.order),le_sub_iff_add_le'.mpr (by exact_mod_cast j.order),le_sub_iff_add_le'.mpr (by exact_mod_cast r)⟩

theorem bandSize (n F : ℕ) :
    (F:ℝ)*n-n≤F*((band n F).card:ℝ) := by
  rw [band,Nat.card_Ioc,Nat.cast_sub (Nat.div_le_self _ _)]
  have e : (F:ℝ)*(n/F:ℕ)≤ n := by exact_mod_cast Nat.mul_div_le n F
  linarith only [e]

#print axioms fit
#print axioms bounds
#print axioms bandSize
end LocalLegendre.RunAkitaKomagatake
