import Conjectures.Goldbach.LocalLegendreSpectralSaving

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

def primitive (X T : ℝ) := wave (nontrivialZerosUpTo T) (fun z => coeff X z / z)

theorem deriv_primitive (X T t : ℝ) :
    HasDerivAt (primitive X T) (signal X T t) t := by
  unfold primitive signal wave
  apply HasDerivAt.fun_sum
  intro z hz
  have hz0 : z ≠ 0 := by
    have hp := (mem_nontrivialZerosUpTo.mp hz).2.1
    exact fun e => by simp [e] at hp
  apply ((((hasDerivAt_id (t:ℂ) |>.comp_ofReal).const_mul z).cexp).const_mul
    (coeff X z / z)).congr_deriv
  simp only [id_eq]
  field_simp

def shift (X x : ℝ) := log x - log X

theorem primitive_eq {X x : ℝ} (hX : 0 < X) (hx : 0 < x) (T : ℝ) :
    (X:ℂ) * primitive X T (shift X x) =
      ∑ z ∈ nontrivialZerosUpTo T, (zeroMultiplicity z:ℂ) * ((x:ℂ)^z/z) := by
  unfold primitive wave
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro z _
  dsimp only
  rw [coeff,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ←Complex.ofReal_log hx.le]
  have he : (X:ℂ) * Complex.exp ((z-1)*Real.log X) * Complex.exp (z*shift X x) =
      Complex.exp (↑(Real.log x)*z) := by
    have e : Complex.exp (Real.log X : ℂ) = X := by
      rw [←Complex.ofReal_exp,Real.exp_log hX]
    conv => lhs; lhs; lhs; rw [←e]
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    unfold shift
    push_cast
    ring
  rw [←he]
  ring

def pp (x : ℝ) := Chebyshev.psi x - Chebyshev.theta x

theorem pp_mono : Monotone pp := by
  intro x y h
  unfold pp
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono h))
  · exact fun i _ _ => ArithmeticFunction.vonMangoldt_nonneg

def budget (X T x : ℝ) :=
  X * (∫ t in (0:ℝ)..shift X x, ‖signal X T t‖) + pp x

theorem budget_inc {X x y : ℝ} (hX : 0<X) (hx : 0<x) (h : x ≤ y) (T : ℝ) :
    ‖(X:ℂ)*primitive X T (shift X y) - (X:ℂ)*primitive X T (shift X x)‖ +
      (pp y - pp x) ≤ budget X T y - budget X T x := by
  have hl : shift X x ≤ shift X y := sub_le_sub (Real.log_le_log hx h) le_rfl
  have hc := signal_cont X T
  have hi := intervalIntegral.norm_integral_le_integral_norm
    (f:=signal X T) (μ:=volume) hl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => deriv_primitive X T t) (hc.intervalIntegrable ..)] at hi
  have he := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.norm.intervalIntegrable 0 (shift X x)) (hc.norm.intervalIntegrable _ (shift X y))
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hX.le]
  unfold budget
  rw [←he]
  linarith only [mul_le_mul_of_nonneg_left hi hX.le]

theorem budget_mono {X x y : ℝ} (hX : 0<X) (hx : 0<x) (h : x ≤ y) (T : ℝ) :
    budget X T x ≤ budget X T y := by
  have hb := budget_inc hX hx h T
  exact sub_nonneg.mp ((add_nonneg (norm_nonneg _) (sub_nonneg.mpr (pp_mono h))).trans hb)

def remZ (X T x : ℝ) : ℂ :=
  (Chebyshev.psi x:ℂ) - ((x:ℂ)+(-deriv riemannZeta 0/riemannZeta 0) -
    (X:ℂ) * primitive X T (shift X x))

def discrepancy (x y : ℝ) := |Chebyshev.theta y - Chebyshev.theta x - (y-x)|

theorem variation {X x y : ℝ} (hX : 0<X) (hx : 0<x) (h : x ≤ y) (T : ℝ) :
    discrepancy x y ≤ budget X T y - budget X T x + ‖remZ X T y‖ + ‖remZ X T x‖ := by
  have he : ((Chebyshev.theta y - Chebyshev.theta x - (y-x):ℝ):ℂ) =
      remZ X T y - remZ X T x -
        ((X:ℂ)*primitive X T (shift X y) - (X:ℂ)*primitive X T (shift X x)) -
        ((pp y - pp x:ℝ):ℂ) := by
    unfold remZ pp
    push_cast
    ring
  rw [discrepancy,←Real.norm_eq_abs,←Complex.norm_real,he]
  apply (norm_sub_le ..).trans
  rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (pp_mono h))]
  apply (add_le_add (norm_sub_le ..) le_rfl).trans
  linarith only [budget_inc hX hx h T,norm_sub_le (remZ X T y) (remZ X T x)]

end LocalLegendre.Spectral
