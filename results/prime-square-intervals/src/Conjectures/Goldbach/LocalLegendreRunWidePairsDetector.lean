import Conjectures.Goldbach.LocalLegendreRunWidePairsSaving
import Conjectures.Goldbach.LocalLegendreRunTandemEnvelope

/-! A genuine large-value theorem on whole families of disjoint windows, with the hypotheses on the original coefficients. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunWidePairs
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}
open LocalLegendre.RunTandem (Size slack Boxes loadSq observed powered envelope divisors edge)

theorem detector (s : Size N ((2*M)^k)) (lo : N^(79/100:ℝ) ≤ (((2*M)^k:ℕ):ℝ)) (y : Boxes Y R H σ K)
    (r : σ ∈ Set.Icc (1/2:ℝ) (84/100)) (j : K ≤ slack N)
    (w : 0 < H) (u : (H:ℝ) ≤ N^(691/1000:ℝ)) (t : edge H R ≤ N^(1001/1000:ℝ))
    (m : 1 ≤ M) (l : k ≤ 2) (a : ∀ n, ‖A n‖ ≤ n.divisors.card)
    (b : ∀ n, n < M → A n = 0)
    (big : ∀ j ∈ range R, ∀ x ∈ Y j, 1/slack N ≤ ‖dirichletPoly A (2*M) x‖) :
    loadSq Y R ≤ N^(397/100*(1-σ)) := by
  have x := s.big
  have xp : 0 < slack N := by linarith only [x]
  have np := zero_lt_one.trans_le s.base
  obtain ⟨f,eq,bound,supp⟩ := polynomial_power A a b k
  have hit (j : ℕ) (i : j ∈ range R) (z : ℂ) (q : z ∈ Y j) :
      1/slack N^2 ≤ ‖dirichletPoly f ((2*M)^k) z‖ := by
    rw [eq,norm_pow]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (big j i z q) k)
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith only [x]) l)
  have h := powered m l
  have g := observed y h
    (fun n i e => supp n (lt_of_not_ge fun v => e (mem_Icc.mpr ⟨v,(mem_Icc.mp i).2⟩)))
    (fun n i => envelope (A:=f) s r (h.sub i) (h.low _ i) l (bound _ (h.sub i)))
    (by positivity) (by positivity : 0 < N^(1001/1000:ℝ)) w t xp.le
    (fun _ p q => divisors s p q) (by positivity) hit
  rw [div_pow,one_pow,←div_eq_mul_one_div,div_le_iff₀ (by positivity)] at g
  exact g.trans (saving s lo r y.nn j u)

#print axioms detector
end LocalLegendre.RunWidePairs
