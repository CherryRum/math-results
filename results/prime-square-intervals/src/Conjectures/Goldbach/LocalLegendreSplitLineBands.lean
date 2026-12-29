import Conjectures.Goldbach.LocalLegendreSplitLineKernel

/-! Resolve the truncated primitive at height X into a differentiable low part and a high remainder. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
open LocalLegendre.Spectral
namespace LocalLegendre.SplitLine
set_option maxHeartbeats 1100000

def upperZeros (X Q : ℝ) := nontrivialZerosUpTo X \ nontrivialZerosUpTo Q

def high (X Q : ℝ) := wave (upperZeros X Q) (fun z => coeff X z / z)

def density (X Q t : ℝ) := ‖signal X Q t‖^2 + Q^2 * ‖high X Q t‖^2

def amount (X Q x : ℝ) := X * ∫ t in (0:ℝ)..shift X x, density X Q t

theorem high_cont (X Q : ℝ) : Continuous (high X Q) := wave_cont ..

theorem density_cont (X Q : ℝ) : Continuous (density X Q) :=
  ((signal_cont X Q).norm.pow 2).add (continuous_const.mul ((high_cont X Q).norm.pow 2))

theorem density_nonneg (X Q t : ℝ) : 0 ≤ density X Q t := by
  unfold density; positivity

theorem upper_mem {X Q : ℝ} {z : ℂ} (hz : z ∈ upperZeros X Q) :
    riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ Q ≤ |z.im| := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hz
  obtain ⟨u,v,w,_⟩ := mem_nontrivialZerosUpTo.mp a
  exact ⟨u,v,w,le_of_not_gt fun l => b (mem_nontrivialZerosUpTo.mpr ⟨u,v,w,l.le⟩)⟩

theorem decompose {X Q : ℝ} (h : Q ≤ X) (t : ℝ) :
    primitive X X t = primitive X Q t + high X Q t := by
  have sub : nontrivialZerosUpTo Q ⊆ nontrivialZerosUpTo X := by
    intro z hz
    obtain ⟨a,b,c,d⟩ := mem_nontrivialZerosUpTo.mp hz
    exact mem_nontrivialZerosUpTo.mpr ⟨a,b,c,d.trans h⟩
  unfold primitive high wave upperZeros
  rw [add_comm,Finset.sum_sdiff sub]

theorem on_line (rh : RiemannHypothesis) {T : ℝ} {z : ℂ}
    (hz : z ∈ nontrivialZerosUpTo T) : z.re = 1/2 := by
  obtain ⟨a,b,c,_⟩ := mem_nontrivialZerosUpTo.mp hz
  apply rh z a
  · rintro ⟨n,rfl⟩
    have r : ((-2:ℂ)*(n+1)).re = -2*((n:ℝ)+1) := by simp [Complex.mul_re]
    rw [r] at b
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · rintro rfl
    norm_num at c

theorem line_coeff (rh : RiemannHypothesis) {X T : ℝ} (p : 0 < X)
    {z : ℂ} (hz : z ∈ nontrivialZerosUpTo T) :
    ‖coeff X z‖ = (zeroMultiplicity z:ℝ)*X^(-(1/2:ℝ)) := by
  rw [coeff_norm p,on_line rh hz]
  norm_num

theorem line_square {X : ℝ} (p : 0 < X) : (X^(-(1/2:ℝ)))^2 = 1/X := by
  rw [← Real.rpow_mul_natCast p.le]
  norm_num [one_div]
  rw [Real.rpow_neg p.le, Real.rpow_one]

#print axioms decompose
#print axioms line_coeff
end LocalLegendre.SplitLine
