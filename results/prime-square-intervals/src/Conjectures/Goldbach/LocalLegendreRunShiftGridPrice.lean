import Conjectures.Goldbach.LocalLegendreRunShiftGridTax

/-! The fourth power of the cutoff and the costs of the two transfers consume less than one thousandth. -/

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

open RunQuarter (Scales smallX limit)
open Locality (pay)
variable {N a d u H : ℝ} {T i : ℕ}


def budget (H : ℝ) := 2*H*72^4*1296*unitTax*64^4
def fee (N a H : ℝ) (T i : ℕ) :=
  cost (smallX T) i (depth N a) (span N) (H*(1+log T))

theorem price (h : 0 < H) :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a : ℝ}, Regime N T i a →
      fee N a H T i * (64*(1+log T))^4 ≤ N^(2*a+1/1000) := by
  have k : 0 < budget H := by unfold budget unitTax; positivity
  filter_upwards [pay 9 k] with N u T i a r
  have n := r.scales.base
  have p := zero_lt_one.trans_le n
  have t := (RunQuarter.width_one n).trans r.scales.lo
  have v := log_nonneg t
  have x := (short_x r).2.1
  have y := tax_bound r
  have f := u t r.scales.hi
  change 2*(H*(1+log T))*(72*(smallX T:ℝ))^4 * (1296*tax (slots N) (length N a i)) *
    (64*(1+log T))^4 ≤ _
  have q := tax_nn (slots N) (length N a i)
  have g := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left x
    (by norm_num : (0:ℝ) ≤ 72)) 4
  calc
    _ ≤ 2*(H*(1+log T))*(72*N^(2/10000:ℝ))^4 *
        (1296*(unitTax*(1+log T)^4*N^(2*a))) * (64*(1+log T))^4 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left g (by positivity))
        (mul_le_mul_of_nonneg_left y (by norm_num)) (by positivity) (by positivity)
    _ = budget H * (1+log T)^9 * ((N^(2/10000:ℝ))^4 * N^(2*a)) := by unfold budget; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right f (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_mul_natCast p.le,← Real.rpow_add p,←Real.rpow_add p]
      exact Real.rpow_le_rpow_of_exponent_le n (by unfold Locality.e;push_cast;linarith)

#print axioms price
end LocalLegendre.RunShiftGrid
