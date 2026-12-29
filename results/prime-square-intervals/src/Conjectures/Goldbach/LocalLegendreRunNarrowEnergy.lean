import Conjectures.Goldbach.LocalLegendreAmplifyPower

/-! Extend the weighted energy estimate to every nonnegative real part. Control the energy of the powered block, uniform for all powers up to K. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunNarrow
set_option maxHeartbeats 2500000

open AnalyticNumberTheory.DivisorProblems

theorem slab_energy {M k K : ℕ} {b : ℕ → ℂ} {σ L : ℝ}
    (hm : 1 ≤ M) (hk : k ≤ K) (hs : σ ∈ Set.Icc (0:ℝ) 1)
    (_hL : 1 ≤ L) (logP : 1+Real.log ((2*M)^k:ℕ) ≤ 5*L)
    (bound : ∀ n ∈ Icc 1 ((2*M)^k), ‖b n‖ ≤ (n.divisors.card:ℝ)^(2*k))
    (lo : ∀ n, n < M^k → b n = 0) :
    let P := (2*M)^k
    let D := 2^(4*K)
    ∑ n ∈ Icc 1 P, ‖b n‖^2*(n:ℝ)^(-2*σ) ≤ 4^K*5^D*L^D*(P:ℝ)^(1-2*σ) := by
  intro P D
  have hp : 1 ≤ P := Nat.one_le_pow k _ (by omega)
  have pr : (1:ℝ) ≤ P := by exact_mod_cast hp
  have p : 0 < (P:ℝ) := by linarith
  have hlog : 1 ≤ 1+Real.log P := by linarith [Real.log_nonneg pr]
  have hd : 2^(4*k)-1 ≤ D := (Nat.sub_le _ _).trans
    (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 4*k ≤ 4*K by omega))
  have hw (n : ℕ) (hn : M^k ≤ n) : (n:ℝ)^(-2*σ) ≤ 4^K*(P:ℝ)^(-2*σ) := by
    have q : (P:ℝ)/2^k ≤ n := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (show P ≤ n * 2^k by
        dsimp [P]; rw [mul_pow,mul_comm]; exact Nat.mul_le_mul_right _ hn)
    apply (Real.rpow_le_rpow_of_nonpos (by positivity) q (by linarith [hs.1] : -2*σ ≤ 0)).trans
    rw [Real.div_rpow p.le (by positivity),div_eq_mul_inv,← Real.rpow_neg (by positivity : (0:ℝ) ≤ 2^k),mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      (by linarith [hs.2] : -(-2*σ) ≤ 2)).trans
    rw [Real.rpow_two,← pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hk
  calc
    _ ≤ ∑ n ∈ Icc 1 P, (n.divisors.card:ℝ)^(4*k)*(4^K*(P:ℝ)^(-2*σ)) := by
      apply sum_le_sum
      intro n hn
      rcases lt_or_ge n (M^k) with a|a
      · rw [lo _ a,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]; positivity
      · apply mul_le_mul _ (hw n a) (by positivity) (by positivity)
        rw [show 4*k = 2*k*2 by omega,pow_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (bound n hn) _
    _ ≤ ((P:ℝ)*(1+Real.log P)^(2^(4*k)-1))*(4^K*(P:ℝ)^(-2*σ)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_card_divisors_pow_le _ _) (by positivity)
    _ ≤ ((P:ℝ)*(5*L)^D)*(4^K*(P:ℝ)^(-2*σ)) := by
      have he := (pow_le_pow_right₀ hlog hd).trans (pow_le_pow_left₀ (by linarith) logP D)
      gcongr
    _ = _ := by
      rw [mul_pow,show 1-2*σ=1+(-2)*σ by ring,Real.rpow_add p,Real.rpow_one]
      ring

#print axioms slab_energy
end LocalLegendre.RunNarrow
