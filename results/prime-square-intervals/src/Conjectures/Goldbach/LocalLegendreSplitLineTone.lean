import Conjectures.Goldbach.LocalLegendreSplitLineCompact
import Conjectures.Goldbach.LocalLegendreSpectralEmpty

/-! Remove the common real exponential exactly. Every resulting term has frequency linear in the zero ordinate. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
open LocalLegendre.Spectral
namespace LocalLegendre.SplitLine
set_option maxHeartbeats 1400000

structure WindowSpec where
  d : ℝ
  pos : 0 < d
  small : d ≤ 1/8

def WindowSpec.radius (σ : WindowSpec) := 1-2*σ.d

variable (σ : WindowSpec)

theorem WindowSpec.rad_pos : 0 < σ.radius := by
  unfold WindowSpec.radius
  linarith [σ.small]

theorem WindowSpec.rad_le : σ.radius ≤ 1 := by
  unfold WindowSpec.radius
  linarith [σ.pos]

def mid (n : ℕ) := 1/(n:ℝ)
def spanStep (n : ℕ) := σ.radius/(n:ℝ)

def step (n : ℕ) := σ.d/(n:ℝ)
def slide (n : ℕ) (R u : ℝ) := mid n + spanStep σ n/R*u
def tone (n : ℕ) (z : ℂ) :=
  ((n:ℂ)^2*(coeff ((n:ℝ)^2) z/z)) *
    Complex.exp (z * (↑(mid n):ℂ)-↑(mid n/2:ℝ)) * (Complex.exp (z * step σ n) - 1)
def rate (n : ℕ) (R : ℝ) (z : ℂ) := z.im * (spanStep σ n/R)
def chord (n : ℕ) (R T u : ℝ) :=
  ∑ z ∈ nontrivialZerosUpTo T, tone σ n z * rotate (rate σ n R z) u
def base (n : ℕ) (t : ℝ) := (n:ℝ)^2*exp t

theorem shift_base {n : ℕ} (p : 0 < n) (t : ℝ) :
    shift ((n:ℝ)^2) (base n t) = t := by
  rw [shift,base,Real.log_mul (by positivity) (by positivity),Real.log_exp]
  ring

theorem chord_eq (rh : RiemannHypothesis) {n : ℕ} (p : 0 < n) (R T u : ℝ) :
    chord σ n R T u =
      (exp (-(slide σ n R u)/2):ℂ) *
        (zeroPath n T (base n (slide σ n R u+step σ n))-zeroPath n T (base n (slide σ n R u))) := by
  unfold zeroPath chord primitive wave
  rw [shift_base p,shift_base p,←mul_sub,←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro z hz
  dsimp only
  have v : z = (1:ℂ)/2 + (z.im:ℂ)*Complex.I := by
    conv => lhs; rw [←Complex.re_add_im z,on_line rh hz]
    push_cast
    rfl
  have e : (exp (-(slide σ n R u)/2):ℂ) * Complex.exp (z * slide σ n R u) =
      Complex.exp (z * (↑(mid n):ℂ)-↑(mid n/2:ℝ)) * rotate (rate σ n R z) u := by
    rw [Complex.ofReal_exp,←Complex.exp_add,rotate,←Complex.exp_add]
    congr 1
    unfold rate slide
    push_cast
    linear_combination ((spanStep σ n:ℂ)/R*u)*v
  rw [Complex.ofReal_add,mul_add,Complex.exp_add,tone,
    show ∀ a b c d : ℂ, a*b*c*d = a*(b*d)*c from fun a b c d => by ring,←e]
  push_cast
  ring

theorem step_size {n : ℕ} (p : 0 < n) : 0 < step σ n ∧ step σ n ≤ 1/8 := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast p
  exact ⟨div_pos σ.pos (by positivity), (div_le_self σ.pos.le h).trans σ.small⟩

#print axioms chord_eq
end LocalLegendre.SplitLine
