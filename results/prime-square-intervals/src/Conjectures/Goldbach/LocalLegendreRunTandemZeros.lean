import Conjectures.Goldbach.LocalLegendreRunTandemPairs
import Conjectures.Goldbach.LocalLegendreLocalityBasics
import Conjectures.Goldbach.LocalLegendreHybridBand

/-! Apply the two-parameter estimate to zeta zeros detected on a dyadic block. Unit interval occupancy comes from the zeta library. -/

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

open private unit_interval_zero_count from AnalyticNumberTheory.PrimeDistribution.HuxleyDensity

def selected (N : ℝ) (M : ℕ) :=
  ∃ k : ℕ, k ≤ 2 ∧ N^(77/100:ℝ) ≤ (((2*M)^k:ℕ):ℝ) ∧
    (((2*M)^k:ℕ):ℝ) ≤ N^(93/100:ℝ)

theorem losses (c : 0 < C) : ∀ᶠ N : ℝ in atTop, ∀ {t : ℝ},1 ≤ t → t ≤ height N →
    C*(1+log t) ≤ slack N := by
  filter_upwards [Locality.pay 1 c,eventually_ge_atTop (1:ℝ)] with N e i t j k
  have q := e j k
  rw [pow_one] at q
  exact q.trans (Real.rpow_le_rpow_of_exponent_le i Locality.small_e)

theorem zeros :
    ∀ᶠ N : ℝ in atTop, ∀ {T M : ℕ} {σ : ℝ} {Z : Finset ℂ} {A : ℕ → ℂ},
      1 ≤ T → (T:ℝ) ≤ height N → 1 ≤ M → selected N M →
      σ ∈ Set.Icc (1/2:ℝ) (84/100) →
      (∀ n, ‖A n‖ ≤ n.divisors.card) → (∀ n, n < M → A n = 0) →
      (∀ z ∈ Z,riemannZeta z=0 ∧ σ ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧
        z.im ≤ 2*T ∧ z.im ≤ height N) →
      (∀ z ∈ Z,1/(64*(1+log T)) ≤ ‖dirichletPoly A (2*M) z‖) →
      loadSq (cell N Z) (count N) ≤ N^(38/10*(1-σ)) ∧
      ((nearPairs N Z).card:ℝ) ≤ 32*N^(38/10*(1-σ)) := by
  obtain ⟨K,p,q⟩ := unit_interval_zero_count
  filter_upwards [room,losses p,losses (by norm_num : (0:ℝ)<64)]
    with N s g h T M σ Z A t v m d r a b z hit
  obtain ⟨k,l,i,j⟩ := d
  have size : Size N ((2*M)^k) := ⟨s,i,j⟩
  have u : 1 ≤ (T:ℝ) := by exact_mod_cast t
  have l0 := log_nonneg u
  have y := q t r.1 Z (fun x e => by
    obtain ⟨f,aa,bb,cc,dd,_⟩ := z x e
    exact ⟨f,aa,bb,cc,dd⟩)
  have pos (x : ℂ) (e : x ∈ Z) : 0 ≤ x.im ∧ x.im ≤ height N :=
    ⟨(Nat.cast_nonneg _).trans (z x e).2.2.2.1,(z x e).2.2.2.2.2⟩
  have re (x : ℂ) (e : x ∈ Z) : x.re ∈ Set.Icc σ (σ+1) :=
    ⟨(z x e).2.1,by linarith [(z x e).2.2.1,r.1]⟩
  have big (x : ℂ) (e : x ∈ Z) : 1/slack N ≤ ‖dirichletPoly A (2*M) x‖ :=
    (one_div_le_one_div_of_le (by positivity) (h u v)).trans (hit x e)
  have w := critical size r m l a b re (fun x e => (pos x e).1)
    (fun u' => (y u').trans (g u v)) big
  refine ⟨w,?_⟩
  apply (pairs_le (zero_lt_one.trans_le s.base)
    (fun x e => by rw [abs_of_nonneg (pos x e).1]; exact (pos x e).2)).trans
  exact mul_le_mul_of_nonneg_left w (by norm_num)

#print axioms losses
#print axioms zeros
end LocalLegendre.RunTandem
