import Conjectures.Goldbach.LocalLegendreRunTandemRoom

/-! The third power has support ratio eight and a sixth-power divisor envelope. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunTriplePairs
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}
open LocalLegendre.RunTandem (Room slack Block)

structure Size (N : ℝ) (P : ℕ) : Prop extends Room N where
  large : 216 ≤ slack N
  lo : N^(79/100:ℝ) ≤ P
  hi : (P:ℝ) ≤ N^(1983/2000:ℝ)

theorem small_length (s : Size N P) : (P:ℝ) ≤ N :=
  s.hi.trans ((Real.rpow_le_rpow_of_exponent_le s.base
    (by norm_num : (1983/2000:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))

theorem one_length (s : Size N P) : 1 ≤ (P:ℝ) :=
  (Real.one_le_rpow s.base (by norm_num : (0:ℝ) ≤ 79/100)).trans s.lo

theorem divisors (s : Size N P) (i : 1 ≤ n) (j : n ≤ P*P) :
    (n.divisors.card:ℝ) ≤ slack N := by
  apply s.div n i
  apply le_trans (Nat.cast_le.mpr j)
  rw [Nat.cast_mul,sq]
  exact mul_self_le_mul_self (Nat.cast_nonneg _) (small_length s)

theorem envelope (s : Size N P) (r : σ ∈ Set.Icc (1/2:ℝ) (76/100))
    (i : n ∈ Icc 1 P) (j : P ≤ 8*n) (k' : k ≤ 3)
    (a : ‖A n‖ ≤ (n.divisors.card:ℝ)^(2*k)) :
    ‖A n‖*(n:ℝ)^(-σ) ≤ slack N^7*(P:ℝ)^(-σ) := by
  have b := s.big
  have p := zero_lt_one.trans_le (one_length s)
  have t : (P:ℝ)/8 ≤ n := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show P ≤ n*8 by rw [mul_comm];exact j)
  have tx : (n:ℝ)^(-σ) ≤ slack N*(P:ℝ)^(-σ) := by
    apply (Real.rpow_le_rpow_of_nonpos (by positivity) t (by linarith [r.1] : -σ ≤ 0)).trans
    rw [Real.div_rpow p.le (by norm_num),div_eq_mul_inv,
      ←Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8),neg_neg,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
      (by linarith [r.2] : σ ≤ 1)).trans
    rw [Real.rpow_one]
    linarith only [b]
  obtain ⟨lo,hi⟩ := mem_Icc.mp i
  have val := divisors s lo (hi.trans (Nat.le_mul_of_pos_right _ (lo.trans hi)))
  have z := (a.trans (pow_le_pow_left₀ (by positivity) val _)).trans
    (pow_le_pow_right₀ (by linarith only [b] : 1 ≤ slack N) (show 2*k ≤ 6 by omega))
  exact (mul_le_mul z tx (by positivity) (by positivity)).trans_eq (by ring)

theorem powered (h : 1 ≤ M) (k' : k ≤ 3) :
    Block (Icc (M^k) ((2*M)^k)) ((2*M)^k) 8 := by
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

#print axioms small_length
#print axioms one_length
#print axioms divisors
#print axioms envelope
#print axioms powered
end LocalLegendre.RunTriplePairs
