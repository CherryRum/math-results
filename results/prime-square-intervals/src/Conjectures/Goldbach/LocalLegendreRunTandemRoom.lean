import Conjectures.Goldbach.LocalLegendreRunTandemSquare
import Conjectures.Goldbach.LocalLegendreSpectralBudget
import AnalyticNumberTheory.ExponentialSums.LinearAndWeyl

/-! One small common power absorbs coefficient, spacing and logarithm losses, uniformly in the amplified length. -/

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

def slack (N : ℝ) := N^(1/10000:ℝ)

structure Room (N : ℝ) : Prop where
  base : 1 ≤ N
  big : 200 ≤ slack N
  log : 1+2*Real.log N ≤ slack N
  div : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ N^2 → (n.divisors.card:ℝ) ≤ slack N

theorem room : ∀ᶠ N : ℝ in atTop, Room N := by
  obtain ⟨D,d,k⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow
    (by norm_num : (0:ℝ) < 1/40000)
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10000)).eventually_ge_atTop 200,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20000)).eventually_ge_atTop D,
    Spectral.swallow 1 (by norm_num : (0:ℝ) < 3) (by norm_num : (0:ℝ)<1/10000)]
    with N t l b w r
  rw [pow_one] at r
  have np := zero_lt_one.trans_le t
  refine ⟨t,b,by unfold slack;linarith only [l,r],?_⟩
  intro n i j
  apply (k n i).trans
  apply (mul_le_mul w (Real.rpow_le_rpow (by positivity) j (by norm_num : (0:ℝ) ≤ 1/40000))
    (by positivity) (by positivity)).trans_eq
  rw [←Real.rpow_natCast_mul np.le,←Real.rpow_add np]
  unfold slack
  norm_num

structure Size (N : ℝ) (P : ℕ) : Prop extends Room N where
  lo : N^(77/100:ℝ) ≤ P
  hi : (P:ℝ) ≤ N^(93/100:ℝ)

theorem small_length (s : Size N P) : (P:ℝ) ≤ N :=
  s.hi.trans ((Real.rpow_le_rpow_of_exponent_le s.base
    (by norm_num : (93/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))

theorem one_length (s : Size N P) : 1 ≤ (P:ℝ) :=
  (Real.one_le_rpow s.base (by norm_num : (0:ℝ) ≤ 77/100)).trans s.lo

theorem divisors (s : Size N P) (i : 1 ≤ n) (j : n ≤ P*P) :
    (n.divisors.card:ℝ) ≤ slack N := by
  apply s.div n i
  apply le_trans (Nat.cast_le.mpr j)
  rw [Nat.cast_mul,sq]
  exact mul_self_le_mul_self (Nat.cast_nonneg _) (small_length s)

#print axioms room
#print axioms small_length
#print axioms one_length
#print axioms divisors
end LocalLegendre.RunTandem
