import Conjectures.Goldbach.LocalLegendreSpectralSplit

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

def bulk (N e : ℝ) := wave (bulkZeros N e) (coeff (N^2))
def rightWave (N e : ℝ) := wave (rightZeros N e) (coeff (N^2))

theorem signal_split (N e t : ℝ) :
    signal (N^2) (N^(1+e)) t = rightWave N e t + bulk N e t := by
  unfold signal rightWave bulk wave rightZeros bulkZeros box
  exact (sum_filter_add_sum_filter_not ..).symm

theorem bulk_cont (N e : ℝ) : Continuous (bulk N e) := wave_cont ..

theorem small_right_wave {e : ℝ} (he : 0<e) (he' : e ≤ 1/100) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ t ∈ Set.Icc (0:ℝ) 2,
      (log N)^k * ‖rightWave N e t‖ ≤ 1 := by
  filter_upwards [right_mass he he' (k+1),eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (exp 2)] with N h hn hl
  intro t ht
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  apply le_trans _ h
  rw [pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg lp.le k)
  unfold rightWave wave
  apply (norm_sum_le ..).trans
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro z hz
  have h1 := (mem_nontrivialZerosUpTo.mp (mem_filter.mp hz).1).2.2.1
  rw [norm_mul,coeff_norm (by positivity),Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm (log N)]
  exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr
    ((mul_le_of_le_one_left ht.1 h1.le).trans ht.2)).trans hl) (by positivity)

theorem bulk_energy {e : ℝ} (he : 0<e) (he' : e ≤ 1/100) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℝ in atTop,
      (∫ t in (0:ℝ)..2, ‖bulk N e t‖^2) ≤ C*(log N)^24*N^(-gain e) := by
  obtain ⟨A,hA,HA⟩ := subset_energy
  obtain ⟨C,hC,HC⟩ := bulk_mass he he'
  refine ⟨3*A*C,by positivity,?_⟩
  filter_upwards [HC,eventually_ge_atTop (2:ℝ)] with N h hn
  have np : 0<N := by linarith
  let T := N^(1+e)
  have hT : 2 ≤ T := hn.trans (Real.self_le_rpow_of_one_le (by linarith) (by linarith))
  have tl : log (T+2) ≤ 3*log N := by
    have hh := Real.log_le_log (show 0<T+2 by linarith) (show T+2 ≤ 2*T by linarith)
    rw [Real.log_mul (by norm_num) (by linarith : T ≠ 0)] at hh
    have ht : log T = (1+e)*log N := Real.log_rpow np _
    nlinarith [Real.log_nonneg (show 1≤N by linarith),Real.log_le_log (by norm_num) hn,
      mul_le_mul_of_nonneg_right he' (Real.log_nonneg (show 1≤N by linarith))]
  have lt0 := Real.log_nonneg (show 1 ≤ T+2 by linarith)
  apply (HA (by positivity : 0 < N^2) hT (bulkZeros N e) (filter_subset ..)).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left tl hA.le) h (by positivity)
    (by positivity [Real.log_nonneg (show 1≤N by linarith)])).trans_eq
  ring

theorem signal_majorant {e : ℝ} (he : 0<e) (he' : e ≤ 1/100) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ t ∈ Set.Icc (0:ℝ) 2,
      (log N)^k * ‖signal (N^2) (N^(1+e)) t‖ ≤
        2 + ((log N)^k)^2*‖bulk N e t‖^2 := by
  filter_upwards [small_right_wave he he' k,eventually_gt_atTop (1:ℝ)] with N h hn
  intro t ht
  rw [signal_split]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg (log_pos hn).le k)).trans
  nlinarith only [h t ht,sq_nonneg ((log N)^k*‖bulk N e t‖-1/2)]

end LocalLegendre.Spectral
