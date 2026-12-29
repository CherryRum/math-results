import Conjectures.Goldbach.LocalLegendreRunArcPairsZeros

/-! The fourth power has support ratio sixteen and a divisor bound of order eight. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFlex.Pairs
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}

def slack (N : ℝ) := N^(1/80000:ℝ)

structure Room (N : ℝ) : Prop where
  base : 1 ≤ N
  big : 408 ≤ slack N
  log : 1+2*Real.log N ≤ slack N
  div : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ N^2 → (n.divisors.card:ℝ) ≤ slack N

theorem room : ∀ᶠ N : ℝ in atTop, Room N := by
  obtain ⟨D,d,k⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow
    (by norm_num : (0:ℝ) < 1/320000)
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/80000)).eventually_ge_atTop 408,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/160000)).eventually_ge_atTop D,
    Spectral.swallow 1 (by norm_num : (0:ℝ) < 3) (by norm_num : (0:ℝ)<1/80000)]
    with N t l b w r
  rw [pow_one] at r
  have np := zero_lt_one.trans_le t
  refine ⟨t,b,by unfold slack;linarith only [l,r],?_⟩
  intro n i j
  apply (k n i).trans
  apply (mul_le_mul w (Real.rpow_le_rpow (by positivity) j (by norm_num : (0:ℝ) ≤ 1/320000))
    (by positivity) (by positivity)).trans_eq
  rw [←Real.rpow_natCast_mul np.le,←Real.rpow_add np]
  unfold slack
  norm_num

theorem wider (s : Room N) : RunTandem.Room N := by
  have t : slack N ≤ RunTandem.slack N :=
    Real.rpow_le_rpow_of_exponent_le s.base (by norm_num)
  exact ⟨s.base,(by linarith only [s.big,t]),s.log.trans t,fun n i j => (s.div n i j).trans t⟩

open RunTandem (Block)

structure Size (N : ℝ) (P : ℕ) : Prop extends Room N where
  lo : N^(7982/10000:ℝ) ≤ P
  hi : (P:ℝ) ≤ N^(1983/2000:ℝ)

theorem small_length (s : Size N P) : (P:ℝ) ≤ N :=
  s.hi.trans ((Real.rpow_le_rpow_of_exponent_le s.base
    (by norm_num : (1983/2000:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))

theorem one_length (s : Size N P) : 1 ≤ (P:ℝ) :=
  (Real.one_le_rpow s.base (by norm_num : (0:ℝ) ≤ 7982/10000)).trans s.lo

theorem divisors (s : Size N P) (i : 1 ≤ n) (j : n ≤ P*P) :
    (n.divisors.card:ℝ) ≤ slack N := by
  apply s.div n i
  apply le_trans (Nat.cast_le.mpr j)
  rw [Nat.cast_mul,sq]
  exact mul_self_le_mul_self (Nat.cast_nonneg _) (small_length s)

theorem envelope (s : Size N P) (r : σ ∈ Set.Icc (1/2:ℝ) (751/1000))
    (i : n ∈ Icc 1 P) (j : P ≤ 16*n) (k' : k ≤ 4)
    (a : ‖A n‖ ≤ (n.divisors.card:ℝ)^(2*k)) :
    ‖A n‖*(n:ℝ)^(-σ) ≤ slack N^9*(P:ℝ)^(-σ) := by
  have b := s.big
  have p := zero_lt_one.trans_le (one_length s)
  have t : (P:ℝ)/16 ≤ n := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show P ≤ n*16 by rw [mul_comm];exact j)
  have tx : (n:ℝ)^(-σ) ≤ slack N*(P:ℝ)^(-σ) := by
    apply (Real.rpow_le_rpow_of_nonpos (by positivity) t (by linarith [r.1] : -σ ≤ 0)).trans
    rw [Real.div_rpow p.le (by norm_num),div_eq_mul_inv,
      ←Real.rpow_neg (by norm_num : (0:ℝ) ≤ 16),neg_neg,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16)
      (by linarith [r.2] : σ ≤ 1)).trans
    rw [Real.rpow_one]
    linarith only [b]
  obtain ⟨lo,hi⟩ := mem_Icc.mp i
  have val := divisors s lo (hi.trans (Nat.le_mul_of_pos_right _ (lo.trans hi)))
  have z := (a.trans (pow_le_pow_left₀ (by positivity) val _)).trans
    (pow_le_pow_right₀ (by linarith only [b] : 1 ≤ slack N) (show 2*k ≤ 8 by omega))
  exact (mul_le_mul z tx (by positivity) (by positivity)).trans_eq (by ring)

theorem powered (h : 1 ≤ M) (k' : k ≤ 4) :
    Block (Icc (M^k) ((2*M)^k)) ((2*M)^k) 16 := by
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

#print axioms room
#print axioms wider
#print axioms small_length
#print axioms one_length
#print axioms divisors
#print axioms envelope
#print axioms powered
end LocalLegendre.RunFlex.Pairs
