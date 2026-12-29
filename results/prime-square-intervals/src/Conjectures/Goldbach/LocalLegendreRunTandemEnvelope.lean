import Conjectures.Goldbach.LocalLegendreRunTandemRoom

/-! Convert bounded divisor coefficients on a dyadic block to the common vertical envelope after at most one squaring. -/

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
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}

theorem envelope (s : Size N P) (r : σ ∈ Set.Icc (1/2:ℝ) (84/100))
    (i : n ∈ Icc 1 P) (j : P ≤ 4*n) (k' : k ≤ 2)
    (a : ‖A n‖ ≤ (n.divisors.card:ℝ)^(2*k)) :
    ‖A n‖*(n:ℝ)^(-σ) ≤ slack N^5*(P:ℝ)^(-σ) := by
  have b := s.big
  have p := zero_lt_one.trans_le (one_length s)
  have t : (P:ℝ)/4 ≤ n := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show P ≤ n*4 by rw [mul_comm];exact j)
  have tx : (n:ℝ)^(-σ) ≤ slack N*(P:ℝ)^(-σ) := by
    apply (Real.rpow_le_rpow_of_nonpos (by positivity) t (by linarith [r.1] : -σ ≤ 0)).trans
    rw [Real.div_rpow p.le (by norm_num),div_eq_mul_inv,
      ←Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),neg_neg,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (by linarith [r.2] : σ ≤ 1)).trans
    rw [Real.rpow_one]
    linarith only [b]
  obtain ⟨lo,hi⟩ := mem_Icc.mp i
  have val := divisors s lo (hi.trans (Nat.le_mul_of_pos_right _ (lo.trans hi)))
  have z := (a.trans (pow_le_pow_left₀ (by positivity) val _)).trans
    (pow_le_pow_right₀ (by linarith only [b] : 1 ≤ slack N) (show 2*k ≤ 4 by omega))
  exact (mul_le_mul z tx (by positivity) (by positivity)).trans_eq (by ring)

theorem powered (h : 1 ≤ M) (k' : k ≤ 2) :
    Block (Icc (M^k) ((2*M)^k)) ((2*M)^k) 4 := by
  have i : 1 ≤ M^k := Nat.one_le_pow k _ h
  have j : 1 ≤ (2*M)^k := Nat.one_le_pow k _ (by omega)
  refine ⟨j,by decide,?_,?_⟩
  · intro n a
    obtain ⟨p,t⟩ := mem_Icc.mp a
    exact mem_Icc.mpr ⟨i.trans p,t⟩
  intro n a
  rw [mul_pow]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide : 0 < 2) k').trans le_rfl)
    (mem_Icc.mp a).1

#print axioms envelope
#print axioms powered
end LocalLegendre.RunTandem
