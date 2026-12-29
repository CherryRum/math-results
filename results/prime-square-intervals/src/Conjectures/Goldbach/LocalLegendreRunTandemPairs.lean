import Conjectures.Goldbach.LocalLegendreRunTandemBlock
import Conjectures.Goldbach.LocalLegendreRunTandemGram

/-! An explicit bound on all ordered close pairs, including the diagonal and pairs separated by a cell boundary. -/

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

def nearPairs (N : ℝ) (Z : Finset ℂ) :=
  (Z ×ˢ Z).filter fun p => |p.1.im-p.2.im| ≤ width N

theorem pairs_le (n : 0 < N) (h : ∀ z ∈ Z, |z.im| ≤ height N) :
    ((nearPairs N Z).card:ℝ) ≤ 32*loadSq (cell N Z) (count N) := by
  have w : 0 < width N := by unfold width; positivity
  have k (p : ℂ × ℂ) (e : p ∈ nearPairs N Z) :
      (1:ℝ) ≤ 2*Locality.kernel (width N) p.1 p.2 := by
    have a : |(p.1.im-p.2.im)/width N| ≤ 1 := by
      rw [abs_div,abs_of_pos w,div_le_iff₀ w,one_mul]
      exact (mem_filter.mp e).2
    unfold Locality.kernel
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith only [sq_abs ((p.1.im-p.2.im)/width N),pow_le_pow_left₀ (abs_nonneg _) a 2]
  have f := sum_le_sum k
  rw [sum_const,nsmul_eq_mul,mul_one,←mul_sum] at f
  have c : (∑ p ∈ nearPairs N Z,Locality.kernel (width N) p.1 p.2) ≤
      gram N Z (fun _ => 1) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) _)
    · rw [sum_product,gram]
      simp
    intro p _ _
    unfold Locality.kernel
    positivity
  linarith only [f,c,gram_card n h]

theorem paired (s : Size N ((2*M)^k)) (r : σ ∈ Set.Icc (1/2:ℝ) (84/100))
    (m : 1 ≤ M) (l : k ≤ 2) (a : ∀ n, ‖A n‖ ≤ n.divisors.card)
    (b : ∀ n, n < M → A n = 0) (x : ∀ z ∈ Z, z.re ∈ Set.Icc σ (σ+1))
    (p : ∀ z ∈ Z, 0 ≤ z.im ∧ z.im ≤ height N)
    (q : ∀ v : ℝ, ((Z.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ slack N)
    (big : ∀ z ∈ Z, 1/slack N ≤ ‖dirichletPoly A (2*M) z‖) :
    ((nearPairs N Z).card:ℝ) ≤ 32*N^(38/10*(1-σ)) := by
  apply (pairs_le (zero_lt_one.trans_le s.base)
    (fun z i => by rw [abs_of_nonneg (p z i).1]; exact (p z i).2)).trans
  exact mul_le_mul_of_nonneg_left (critical s r m l a b x (fun z i => (p z i).1) q big)
    (by norm_num)

#print axioms pairs_le
#print axioms paired
end LocalLegendre.RunTandem
