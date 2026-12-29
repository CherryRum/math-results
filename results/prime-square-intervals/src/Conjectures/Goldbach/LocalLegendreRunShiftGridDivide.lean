import Conjectures.Goldbach.LocalLegendreRunShiftGridCenter
import AnalyticNumberTheory.PrimeDistribution.InghamDetectorPolynomial
import AnalyticNumberTheory.PrimeDistribution.InghamTypeI

/-! Remove one short divisor from a block of consecutive positive integers. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunShiftGrid
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {d l b : ℕ}

theorem phase_product (t : ℝ) (x y : ℕ) : phase t (x*y) = phase t x * phase t y := by
  simpa [phase] using Complex.mul_cpow_ofReal_nonneg
    (Nat.cast_nonneg x) (Nat.cast_nonneg y) (-((t:ℂ)*Complex.I))

theorem slice (p : 1 ≤ d) (h : 1 ≤ l) (t : ℝ) :
    ∑ n ∈ Icc l b with d ∣ n,phase t n =
      phase t d * ∑ m ∈ Icc ((l-1)/d+1) (b/d),phase t m := by
  rw [mul_sum]
  symm
  apply sum_nbij' (fun m => d*m) (fun n => n/d)
  · intro m i
    obtain ⟨k,r⟩ := mem_Icc.mp i
    have a := (Nat.div_lt_iff_lt_mul p).mp (show (l-1)/d < m by omega)
    have z := (Nat.le_div_iff_mul_le p).mp r
    rw [mul_comm m d] at a z
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,z⟩,dvd_mul_right ..⟩
  · intro n i
    obtain ⟨k,r⟩ := mem_filter.mp i
    obtain ⟨a,z⟩ := mem_Icc.mp k
    apply mem_Icc.mpr
    rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul p,Nat.div_mul_cancel r]
    exact ⟨by omega,Nat.div_le_div_right z⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ p
  · exact fun _ i => Nat.mul_div_cancel' (mem_filter.mp i).2
  · exact fun _ _ => (phase_product ..).symm

theorem cutoff (X n : ℕ) (p : 1 ≤ n) :
    inghamDetectorCoeff X n = ∑ d ∈ Icc 1 X, if d ∣ n then (μ d:ℂ) else 0 := by
  rw [inghamDetectorCoeff_eq, ← sum_filter, ← sum_filter]
  congr 1
  ext d
  simp only [mem_filter,Nat.mem_divisors,mem_Icc]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos a p,c⟩,a⟩
  · rintro ⟨⟨_,c⟩,a⟩
    exact ⟨⟨a,by omega⟩,c⟩

def plain (l b : ℕ) (t : ℝ) := ∑ n ∈ Icc l b,phase t n

theorem remove (X : ℕ) (h : 1 ≤ l) (b : ℕ) (t : ℝ) :
    ∑ n ∈ Icc l b, inghamDetectorCoeff X n * phase t n =
    ∑ d ∈ Icc 1 X, ((μ d:ℂ)*phase t d)*plain ((l-1)/d+1) (b/d) t := by
  calc
    _ = ∑ n ∈ Icc l b, ∑ d ∈ Icc 1 X, if d ∣ n then (μ d:ℂ)*phase t n else 0 := by
      apply sum_congr rfl
      intro n i
      rw [cutoff X n (h.trans (mem_Icc.mp i).1),sum_mul]
      simp only [ite_mul,zero_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d i
      rw [← sum_filter,← mul_sum, slice (mem_Icc.mp i).1 h,←mul_assoc]
      rfl

#print axioms phase_product
#print axioms slice
#print axioms cutoff
#print axioms remove
end LocalLegendre.RunShiftGrid
