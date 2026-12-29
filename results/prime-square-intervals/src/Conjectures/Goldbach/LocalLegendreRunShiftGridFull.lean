import Conjectures.Goldbach.LocalLegendreRunShiftGridScale

/-! Apply the known full-height large-value theorem at the second power of the actual block. -/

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


def peak (T i : ℕ) (z : ℂ) :=
  level T ≤ ‖dirichletPoly (coeff (smallX T) (limit T) i) (edge i) z‖

def tariff (a d : ℝ) := RunQuarter.tariff (100001/100000) (2*a) d

theorem log_control (r : Regime N T i a) {P : ℝ} (p : 0 < P) (k : P ≤ N^2) :
    1+log P ≤ 5*(1+log T) := by
  have n := r.scales.base
  have np := zero_lt_one.trans_le n
  have f := log_le_log p k
  rw [log_pow] at f
  have t := r.scales.lo
  unfold RunQuarter.width at t
  have g := log_le_log (by positivity) t
  rw [log_rpow np] at g
  push_cast at f
  linarith [log_nonneg n]

theorem full (h : 0 < H) :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d : ℝ} {Z : Finset ℂ},
    Regime N T i a → d ∈ Set.Icc (16/100:ℝ) (41/100) →
    (∀ z ∈ Z, 1-d ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ v : ℝ, ((Z.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ H*(1+log T)) →
    (∀ z ∈ Z, peak T i z) → (Z.card:ℝ) ≤ N^(tariff a d + Locality.e) := by
  obtain ⟨m,C,c,k⟩ := RunQuarter.power_bound 2 h
  filter_upwards [pay m c] with N y T i a d Z r dep box unit large
  have n := r.scales.base
  have np := zero_lt_one.trans_le n
  have tp := (RunQuarter.width_one n).trans r.scales.lo
  have en : (((2*2^i)^2:ℕ):ℝ) = N^(2*a) := by
    change ((edge i^2:ℕ):ℝ) = _
    rw [Nat.cast_pow,r.power,mul_comm (2:ℝ),Real.rpow_mul np.le,Real.rpow_two]
  have j : N^(2*a) ≤ N^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith [r.hi])
  have t := norm_inghamRieszCoeff (by unfold limit;positivity : 0 < limit T) (smallX T)
  have b := RunTandem.block_coeff t (smallX T) ⌊limit T⌋₊ i
  have g := k (T := T) (M := 2^i) (k := 2) (σ := 1-d) (u := T)
    (by exact_mod_cast tp) (Nat.one_le_pow _ _ (by decide)) le_rfl
    (by constructor <;> linarith [dep.1,dep.2]) tp le_rfl
    (by rw [en];exact log_control r (by positivity) j) _ b.1 b.2 Z
    (fun z s => by
      obtain ⟨a,b,c,e⟩ := box z s
      exact ⟨⟨a,by linarith [dep.2]⟩,c,by linarith⟩) unit large
  rw [en] at g
  have tr : (T:ℝ) ≤ N^(100001/100000:ℝ) := by
    convert r.scales.hi using 2
    unfold RunQuarter.e
    norm_num
  rw [add_comm (tariff a d),Real.rpow_add np]
  exact g.trans (mul_le_mul (y tp r.scales.hi) (RunQuarter.tariff_bound n tr _ d)
    (RunTwoScale.cost_nonneg (by positivity) _) (by positivity))

#print axioms log_control
#print axioms full
end LocalLegendre.RunShiftGrid
