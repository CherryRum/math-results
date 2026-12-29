import Conjectures.Goldbach.LocalLegendreRunTandemEqual
import AnalyticNumberTheory.AnalyticTools.ExponentialMeans

/-! The symmetric integral of one frequency has both an interval bound and an arithmetic spacing bound. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunTandem
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}

open Complex (I)

def osc (r t : ℝ) : ℂ := Complex.exp ((r*t:ℝ)*I)

theorem osc_cont (r : ℝ) : Continuous (osc r) := by unfold osc; fun_prop

theorem osc_size {r : ℝ} (t : 0 < T) :
    ‖∫ x in -T..T, osc r x‖ ≤ 2*T ∧
    (r ≠ 0 → ‖∫ x in -T..T, osc r x‖ ≤ 2/|r|) := by
  have h := symmetricMean_exp t.ne' r
  change (∫ x in -T..T,osc r x) / (2*(T:ℂ)) = _ at h
  rw [div_eq_iff (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr t.ne'))] at h
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos t]
  constructor
  · exact mul_le_of_le_one_left (by positivity) (Real.abs_sinc_le_one _)
  intro a
  rw [Real.sinc_of_ne_zero (mul_ne_zero a t.ne'),abs_div,abs_mul,abs_of_pos t]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
    (by positivity : 0 ≤ |r| * T)) (by positivity : 0 ≤ 2*T)).trans_eq
  field_simp

theorem log_gap (i : a ∈ Icc 1 P) (j : b ∈ Icc 1 P) (h : b < a) :
    0 < log a-log b ∧ 2/(log a-log b) ≤ jump P a b := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast (mem_Icc.mp i).1
  have bp : 0 < (b:ℝ) := by exact_mod_cast (mem_Icc.mp j).1
  have lt : (b:ℝ) < a := by exact_mod_cast h
  have z := sub_pos.mpr (Real.log_lt_log bp lt)
  refine ⟨z,?_⟩
  have d := Real.log_le_sub_one_of_pos (div_pos bp ap)
  rw [Real.log_div bp.ne' ap.ne'] at d
  have e : 1-(log a-log b) ≤ (b:ℝ)/a := by linarith only [d]
  rw [le_div_iff₀ ap] at e
  rw [jump,Nat.cast_sub h.le,div_le_div_iff₀ z (sub_pos.mpr lt)]
  linarith only [e,mul_le_mul_of_nonneg_right
    (show (a:ℝ) ≤ P by exact_mod_cast (mem_Icc.mp i).2) z.le]

theorem oscillation (t : 0 < T) (i : a ∈ Icc 1 P) (j : b ∈ Icc 1 P) :
    ‖∫ x in -T..T, osc (log b-log a) x‖ ≤ cap (2*T) P a b := by
  obtain ⟨l,r⟩ := osc_size (r:=log b-log a) t
  refine le_min l ?_
  unfold fee
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨p,q⟩ := log_gap j i h
    have y := r p.ne'
    rw [abs_of_pos p] at y
    simp only [h.ne,↓reduceIte]
    linarith only [jump_nn P a b,y,q]
  · subst b
    simp only [↓reduceIte]
    linarith only [l,jump_nn P a a]
  obtain ⟨p,q⟩ := log_gap i j h
  have y := r (ne_of_lt (by linarith only [p]))
  rw [abs_sub_comm,abs_of_pos p] at y
  simp only [h.ne',↓reduceIte]
  linarith only [jump_nn P b a,y,q]

#print axioms osc_cont
#print axioms osc_size
#print axioms log_gap
#print axioms oscillation
end LocalLegendre.RunTandem
