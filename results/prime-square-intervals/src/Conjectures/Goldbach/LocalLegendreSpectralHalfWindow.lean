import Conjectures.Goldbach.LocalLegendreSpectralBudget
import Conjectures.Goldbach.LocalLegendreSpectralBand

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

def cut (n : ℕ) := (n:ℝ)*(log n)^4

/-- One narrow frequency band for every real sliding half of the same row. -/
theorem half_window {τ : ℝ} (ht : 0<τ) (hu : τ<5/12) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ cut n ∧ cut n ≤ (n:ℝ)^2 ∧ ((n:ℝ)^2)^τ < cut n ∧
      ((¬∃ p : ℕ, p.Prime ∧ n^2<p ∧ p<(n+1)^2) →
        ∀ s ∈ Set.Icc (0:ℝ) n,
          ‖packet n τ (cut n) ((n:ℝ)^2+s) ((n:ℝ)^2+s+n) - (n:ℂ)‖ ≤ n/log n) := by
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [forced_band ht hu 1,eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp gn).eventually_gt_atTop 1,
    gn.eventually (swallow 4 (C:=1) (r:=1) (by norm_num) (by norm_num))]
    with n H hn hl hs
  have hl' : 1 < log n := hl
  have n2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have h1 : (n:ℝ) < cut n := lt_mul_of_one_lt_right np (one_lt_pow₀ hl' (by decide))
  have h2 : cut n ≤ (n:ℝ)^2 := by
    rw [cut,sq]
    exact mul_le_mul_of_nonneg_left (by simpa using hs) np.le
  have low : ((n:ℝ)^2)^τ ≤ (n:ℝ) := by
    rw [←Real.rpow_natCast_mul np.le]
    exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num; linarith)
  refine ⟨n2.trans h1.le,h2,low.trans_lt h1,?_⟩
  intro hem s h
  have len : (n:ℝ)^2+s+n-((n:ℝ)^2+s) = n := by ring
  have hh := H hem (cut n) ((n:ℝ)^2+s) ((n:ℝ)^2+s+n)
    (n2.trans h1.le) h2 (by linarith [h.1]) (by linarith) (by linarith [h.2])
    (by rw [len,cut]; norm_num; linarith)
  rw [len,pow_one] at hh
  apply (le_div_iff₀ (by linarith : 0 < log n)).mpr
  rw [mul_comm]
  exact hh

theorem prime_of_half_deviation :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) n,
      n/log n < ‖packet n (2/5) (cut n) ((n:ℝ)^2+s) ((n:ℝ)^2+s+n) - (n:ℂ)‖ →
      ∃ p : ℕ, p.Prime ∧ n^2<p ∧ p<(n+1)^2 := by
  filter_upwards [half_window (τ:=2/5) (by norm_num) (by norm_num)] with n H
  intro s hs hd
  exact by_contra fun hem => hd.not_ge (H.2.2.2 hem s hs)

#print axioms half_window
#print axioms prime_of_half_deviation

end LocalLegendre.Spectral
