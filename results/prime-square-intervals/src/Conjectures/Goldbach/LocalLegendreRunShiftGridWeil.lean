import Conjectures.Goldbach.LocalLegendreRunShiftGridCongruence
import Conjectures.Goldbach.LocalLegendreRunShiftGridHarmonic

/-! A single nonzero Fourier mode, using the complete Weil bound from the migrated local library. -/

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

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]

def rate (q : ℕ) (h : ℤ) :=
  (3+2*Real.log q)*((q.divisors.card:ℝ)*Real.sqrt (q.gcd h.natAbs)*Real.sqrt q)

theorem rate_nonneg (h : ℤ) : 0 ≤ rate q h := by
  have v := log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast NeZero.pos q)
  unfold rate
  positivity

theorem root_gcd (h : ℤ) (k : ℕ) :
    Real.sqrt (q.gcd (-(k:ℤ)*h).natAbs) ≤ Real.sqrt (q.gcd h.natAbs) * q.gcd k := by
  have b : 0 < q.gcd k := Nat.gcd_pos_of_pos_left _ (NeZero.pos _)
  have c : 0 < q.gcd h.natAbs := Nat.gcd_pos_of_pos_left _ (NeZero.pos _)
  have d := Nat.le_of_dvd (Nat.mul_pos b c) (Nat.gcd_mul_right_dvd_mul_gcd q k h.natAbs)
  rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
  apply (Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr d)).trans
  rw [Nat.cast_mul,mul_comm,Real.sqrt_mul (by positivity)]
  have t : 1 ≤ (q.gcd k:ℝ) := by exact_mod_cast b
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith⟩

theorem single (h A : ℤ) {L : ℕ} (s : L ≤ q) (k : ℕ) :
    ‖incompleteReciprocal q (-(k:ℤ)*h) A L‖ ≤ rate q h * q.gcd k := by
  have v := log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast NeZero.pos q)
  apply (incompleteReciprocal_norm_le_log _ _ _ s _ (completeKloosterman_gcd_envelope _
    (fun m => completeKloosterman_weil_zmod q m _))).trans
  unfold rate
  apply le_trans _ (le_of_eq (show (3+2*Real.log q)*((q.divisors.card:ℝ)*
    (Real.sqrt (q.gcd h.natAbs)*q.gcd k)*Real.sqrt q) =
    (3+2*Real.log q)*((q.divisors.card:ℝ)*Real.sqrt (q.gcd h.natAbs)*Real.sqrt q)*q.gcd k by ring))
  gcongr
  exact root_gcd h k

def harmonicPiece (q k : ℕ) := (k:ℝ)⁻¹ * q.gcd k

theorem mode_le (h A B : ℤ) {L : ℕ} (s : L ≤ q) (R : ℕ) {k : ℕ} (w : k ∈ Ico 1 q) :
    ‖mode q h A B L R k‖ ≤ q*rate q h*(harmonicPiece q k+harmonicPiece q (q-k)) := by
  obtain ⟨r,t⟩ := mem_Ico.mp w
  unfold mode
  rw [norm_mul, ZMod.val_natCast_of_lt t]
  apply (mul_le_mul (intervalFourier_norm_le_reciprocals B R k r t) (single h A s k)
    (norm_nonneg _) (by positivity)).trans
  unfold harmonicPiece
  rw [Nat.gcd_self_sub_right t.le]
  exact le_of_eq (by ring)

#print axioms rate_nonneg
#print axioms root_gcd
#print axioms single
#print axioms mode_le
end LocalLegendre.RunShiftGrid
