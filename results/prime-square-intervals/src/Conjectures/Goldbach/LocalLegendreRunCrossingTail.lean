import Conjectures.Goldbach.LocalLegendreRunCrossingBalance

/-! Charge only the zeros that are actually detected by the integral, even if they are arbitrarily concentrated in the chosen band. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunCrossing
set_option maxHeartbeats 2500000

open Complex (I)

def testIntegral (T X : ℕ) (z : ℂ) :=
  ∫ v in -(4*(T:ℝ))..4*T, (1/(1+|v|)^4)*
    (‖riemannZeta ((1/2:ℂ)+((z.im+v:ℝ):ℂ)*I)‖*
      ‖dirichletPoly (fun n => (μ n:ℂ)) X ((1/2:ℂ)+((z.im+v:ℝ):ℂ)*I)‖)

theorem threshold {A L Y r σ u : ℝ}
    (a : 0 < A) (l : 0 < L) (y : 1 ≤ Y) (s : σ ≤ r)
    (h : 1/8 ≤ A*L*Y^(1/2-r)*u) : Y^(σ-1/2)/(8*A*L) ≤ u := by
  have p : 0 < Y := by linarith
  rw [show 1/2-r = -(r-1/2) by ring,Real.rpow_neg p.le,←div_eq_mul_inv,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h,Real.rpow_le_rpow_of_exponent_le y (by linarith : σ-1/2 ≤ r-1/2)]

theorem integral_count {A K : ℝ} (a : 0 < A) (k : 0 < K) :
    ∃ B > (0:ℝ),∀ {T X : ℕ} {N σ : ℝ} (S : Finset ℂ), Scales N T → 1 ≤ T →
    σ ∈ Set.Icc (61/100:ℝ) 1 → (X:ℝ) ≤ (T:ℝ)^(1/10000:ℝ) →
    (∀ z ∈ S,σ ≤ z.re ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ v : ℝ,((S.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ K*(1+log T)) →
    (∀ z ∈ S,1/8 ≤ A*(1+log T)*((T:ℝ)^(9/10:ℝ))^(1/2-z.re)*testIntegral T X z) →
    (S.card:ℝ) ≤ B*(1+log T)^9*N^(1593/1000*(1-σ)) := by
  obtain ⟨C,c,h⟩ := RunNarrow.fourth
  refine ⟨C*K*(8*A)^4,by positivity,?_⟩
  intro T X N σ S sc ht s x g cell det
  have t : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have l : 0 < 1+log T := by linarith [log_nonneg t]
  have y := Real.one_le_rpow t (by norm_num : (0:ℝ) ≤ 9/10)
  apply scaled sc t s (Nat.cast_nonneg _) x a c k l
  apply h ht (by positivity) (by positivity)
  · exact fun z j => ⟨(zero_le_one.trans t).trans (g z j).2.1,(g z j).2.2⟩
  · intro j _
    apply le_trans _ (cell (j:ℝ))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z u
    obtain ⟨i,q⟩ := mem_filter.mp u
    have v := (Nat.floor_eq_iff ((zero_le_one.trans t).trans (g z i).2.1)).mp q
    exact mem_filter.mpr ⟨i,v.1,v.2.le⟩
  exact fun z j => threshold a l y (g z j).1 (det z j)

#print axioms threshold
#print axioms integral_count
end LocalLegendre.RunCrossing
