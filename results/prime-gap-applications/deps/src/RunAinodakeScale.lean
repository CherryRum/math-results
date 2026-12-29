import RunNamiIntegers
import RunKitadakeResult
noncomputable section
namespace LocalLegendre.RunAinodake
open Finset Filter Real MeasureTheory
open PrimeGaps (RealWeil)
open scoped ContDiff ComplexConjugate Real ArithmeticFunction
open RunNami
open PrimeGaps.Wings (wt wt_nonneg)
open RunClove RunThyme
open RunTulsi (kernel)
variable {J K U V s : ℕ} {Y α u v : ℝ} {S : Finset ℕ} {x : ℕ → ℝ}
open scoped Classical Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {N n m p q r M D d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C δ κ ρ θ : ℝ}


variable {R A B : ℕ → ℕ}
open RunKitadake (Around)


def step (Y : ℝ) := ⌈20*Y⌉₊
def rad (N : ℕ) (Y : ℝ) := Y/(N:ℝ)^2
def scale (N : ℕ) (Y : ℝ) := 2*(N:ℝ)^2/Y

structure Size (N : ℕ) (Y : ℝ) : Prop where
  start : 8≤N
  low : 1/256≤Y
  high : 4*Y≤N

theorem fit (f : Size N Y) :
    0<N ∧ 0<Y ∧ 0< step Y ∧ 20*Y≤(step Y:ℝ) ∧ (step Y:ℝ)≤276*Y := by
  have y : 0<Y := by linarith only [f.low]
  exact ⟨by have := f.start;omega,y,Nat.ceil_pos.mpr (by positivity),Nat.le_ceil _,
    by unfold step;linarith only [Nat.ceil_lt_add_one (by positivity : 0≤20*Y),f.low]⟩

theorem bounds (f : Size N Y) :
    4*(N:ℝ)≤ scale N Y ∧ scale N Y≤512*(N:ℝ)^2 ∧ 0< scale N Y ∧
    2/scale N Y=rad N Y ∧ 2*rad N Y≤ pad N := by
  obtain ⟨n,y,_⟩ := fit f
  have a : 0<(N:ℝ) := by positivity
  unfold scale rad pad
  refine ⟨(le_div_iff₀ y).mpr ?_,(div_le_iff₀ y).mpr ?_,by positivity,by field_simp,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left f.high a.le,sq_nonneg (N:ℝ)]
  · linarith only [mul_le_mul_of_nonneg_left f.low (sq_nonneg (N:ℝ))]
  field_simp
  linarith only [f.high]

theorem shape (f : Size N Y) : RunKaze.Shape (tube (scale N Y)) (rad N Y) := by
  rw [←(bounds f).2.2.2.1]
  exact shape_ok (bounds f).2.2.1

#print axioms fit
#print axioms bounds
#print axioms shape
end LocalLegendre.RunAinodake
