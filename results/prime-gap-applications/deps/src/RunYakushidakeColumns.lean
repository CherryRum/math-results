import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
namespace LocalLegendre.RunYakushidake
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}


def band (n F : ℕ) := Ioc (n/F) n
def count (a b : ℕ) : ℝ := ((Ioc a b).filter Nat.Prime).card
def scale (F K : ℕ) := F*K+1
def first (n d i : ℕ) := count (i-d) i*log n
def second (n a b i : ℕ) := count (a/i) (b/i)*log n
def length (a b i : ℕ) := ((b/i:ℕ):ℝ)-(a/i:ℕ)
def mass (n F d a b : ℕ) :=
  ∑i∈band n F,(i:ℝ)*first n d i*second n a b i

structure Fits (n F K d a b : ℕ) : Prop where
  pos : 0< n
  cut : 0<F
  shift : 0< d
  room : 2*F*d≤ n
  lower : n^2≤ a
  order : a≤ b
  upper : b≤2*n^2
  size : b-a≤K*n*d

theorem domain (g : Fits n F K d a b) (j : i∈band n F) :
    0< i ∧ i≤ n ∧ n<F*i ∧ 2*d≤ i := by
  obtain ⟨l,u⟩ := mem_Ioc.mp j
  have t := (Nat.div_lt_iff_lt_mul g.cut).mp l
  have v : 2*d*F≤ i*F := by linarith only [t,g.room]
  exact ⟨(Nat.zero_le _).trans_lt l,u,by linarith only [t],le_of_mul_le_mul_right v g.cut⟩

theorem ratio (g : Fits n F K d a b) (j : i∈band n F) :
    n≤ a/i ∧ a/i≤ b/i ∧ b/i≤2*F*n := by
  obtain ⟨p,u,t,_⟩ := domain g j
  refine ⟨(Nat.le_div_iff_mul_le p).mpr ?_,Nat.div_le_div_right g.order,?_⟩
  · linarith only [g.lower,Nat.mul_le_mul_left n u]
  apply le_of_mul_le_mul_right _ p
  linarith only [Nat.div_mul_le_self b i,g.upper,Nat.mul_le_mul_left (2*n) t.le]

theorem quotient (g : Fits n F K d a b) (j : i∈band n F) :
    b/i≤ a/i+scale F K*d := by
  obtain ⟨p,_,t,_⟩ := domain g j
  have s : b≤ a+K*n*d := by have := g.size;omega
  have h : a<(a/i+1)*i := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  apply le_of_mul_le_mul_right _ p
  unfold scale
  linarith only [s,h,Nat.div_mul_le_self b i,Nat.mul_le_mul_left (K*d) t.le,
    Nat.mul_le_mul_right i g.shift]

theorem injective (g : Fits n F K d a b) : Set.InjOn (fun i => a/i) (band n F) := by
  have t (u v : ℕ) (i : u∈band n F) (l : v∈band n F) (j : u< v) : a/v< a/u := by
    obtain ⟨p,_,_⟩ := domain g i
    have q := (domain g l).2.1
    have h := (ratio g l).1
    apply Nat.lt_of_succ_le
    rw [Nat.succ_eq_add_one,Nat.le_div_iff_mul_le p]
    linarith only [Nat.div_mul_le_self a v,Nat.mul_le_mul_left (a/v) (show u+1≤v from j),h,q,j]
  intro u i v l r
  rcases lt_trichotomy u v with y|y|y
  · exact False.elim ((t u v i l y).ne r.symm)
  · exact y
  exact False.elim ((t v u l i y).ne r)

#print axioms domain
#print axioms ratio
#print axioms quotient
#print axioms injective
end LocalLegendre.RunYakushidake
