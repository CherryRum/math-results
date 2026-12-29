import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
namespace LocalLegendre.RunAsahidake
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y r₁ r₂ c : ℝ}
open MeasureTheory

variable {A D₁ U₁ w : ℝ} {f : ℝ → ℝ}

structure Grid where
  step : ℝ
  atPoint : ℕ → ℝ
  select : ℝ → ℝ → Finset ℕ
  keep : ℕ → Prop
  F : ℝ → ℝ
  pos : 0≤ step
  inj : Function.Injective atPoint
  mem : ∀x y : ℝ,∀i : ℕ,i∈select x y ↔ keep i ∧ x< atPoint i ∧ atPoint i≤ y
  increments : ∀x y : ℝ,x≤ y → step*(select x y).card=F y-F x

variable (g : Grid)

def mid (x y : ℝ) := (g.select x y).filter (fun i => g.atPoint i< y)
def total (f : ℝ → ℝ) (x y : ℝ) := g.step * ∑i∈g.select x y,f (g.atPoint i)
def err (x : ℝ) := g.F x-x
def rem (f : ℝ → ℝ) (x y : ℝ) := total g f x y - (∫z in x..y,f z)
  - f y*err g y + f x*err g x

theorem inside (a : i∈mid g x y) :
    g.keep i ∧ x< g.atPoint i ∧ g.atPoint i< y := by
  obtain ⟨t,u⟩ := Finset.mem_filter.mp a
  exact ⟨((g.mem _ _ _).mp t).1,((g.mem _ _ _).mp t).2.1,u⟩

theorem shrink (a : i∈mid g x y) :
    mid g x (g.atPoint i)⊂mid g x y ∧ mid g (g.atPoint i) y⊂mid g x y := by
  obtain ⟨_,l,h⟩ := inside g a
  constructor
  · refine ⟨?_,fun v => (lt_irrefl _ (inside g (v a)).2.2)⟩
    intro j t
    obtain ⟨u,b,d⟩ := inside g t
    exact Finset.mem_filter.mpr ⟨(g.mem _ _ _).mpr ⟨u,b,(d.trans h).le⟩,d.trans h⟩
  refine ⟨?_,fun v => (lt_irrefl _ (inside g (v a)).2.1)⟩
  intro j t
  obtain ⟨u,b,d⟩ := inside g t
  exact Finset.mem_filter.mpr ⟨(g.mem _ _ _).mpr ⟨u,l.trans b,d.le⟩,d⟩

theorem combine (l : x≤ c) (h : c≤ y) (b : IntervalIntegrable f volume x c)
    (d : IntervalIntegrable f volume c y) :
    rem g f x c+rem g f c y=rem g f x y := by
  have e : g.select x y=g.select x c∪g.select c y := by
    ext i
    simp only [Finset.mem_union,g.mem]
    grind
  have v : Disjoint (g.select x c) (g.select c y) := by
    rw [Finset.disjoint_left]
    intro i m n
    exact ((g.mem _ _ _).mp n).2.1.not_ge ((g.mem _ _ _).mp m).2.2
  unfold rem total
  rw [e,Finset.sum_union v,←intervalIntegral.integral_add_adjacent_intervals b d]
  ring

#print axioms inside
#print axioms shrink
#print axioms combine
end LocalLegendre.RunAsahidake
