import Conjectures.Goldbach.LocalLegendreRunShiftGridPrice

/-! Any excess over the short-height target forces a large signed correlation of products. -/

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


def obstruction (N a u : ℝ) (T i : ℕ) :=
  ∃ l r : ℕ, 1 ≤ l ∧ 2^i ≤ l*smallX T ∧ r ≤ edge i ∧
    N^(2*a-42/1000) * (depth N a:ℝ)^2 < pairSum l r (depth N a) u (drift N)

theorem compare {s : ℝ} (r : Regime N T i a)
    (price : fee N a H T i * (64*(1+log T))^4 ≤ N^(2*a+1/1000))
    (bound : s * ((edge i:ℝ)^(1-d) * level T)^4 * (depth N a:ℝ)^2 ≤
      fee N a H T i * (N^(2*a-42/1000) * (depth N a:ℝ)^2)) :
    s ≤ N^(4*a*d-41/1000) := by
  have p := zero_lt_one.trans_le r.scales.base
  have v := log_nonneg ((RunQuarter.width_one r.scales.base).trans r.scales.lo)
  have x : 0 < (depth N a:ℝ) := by exact_mod_cast (depth_est r).1
  rw [←mul_assoc (fee ..)] at bound
  have g := le_of_mul_le_mul_right bound (pow_pos x 2)
  rw [level,←div_eq_mul_one_div,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity),r.power] at g
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((N^a)^(1-d))^4)
  apply g.trans
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right price (by positivity : 0 ≤ N^(2*a-42/1000))).trans
  rw [←Real.rpow_mul p.le,←Real.rpow_mul_natCast p.le,←Real.rpow_add p,←Real.rpow_add p]
  exact le_of_eq (by congr 1;push_cast;ring)

theorem short (h : 0 < H) :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d u : ℝ} {S : Finset ℂ},
    Regime N T i a →
    (∀ z ∈ S, |z.re| ≤ 1 ∧ 1-d ≤ z.re ∧ u ≤ z.im ∧ z.im ≤ u+span N) →
    (∀ v : ℝ, ((S.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ H*(1+log T)) →
    (∀ z ∈ S, peak T i z) →
    (S.card:ℝ) ≤ N^(4*a*d-41/1000) ∨ obstruction N a u T i := by
  filter_upwards [price h] with N b T i a d u S r box unit large
  have v := log_nonneg ((RunQuarter.width_one r.scales.base).trans r.scales.lo)
  obtain ⟨x,_,g⟩ := short_x r
  obtain ⟨l,e,t⟩ := grid_fits r
  obtain ⟨j,k,p,q,m,w⟩ := reduction x (fits r.block g)
    (show 0 ≤ level T by unfold level;positivity) l e t box unit large
  rcases lt_or_ge (N^(2*a-42/1000)*(depth N a:ℝ)^2) (pairSum j k (depth N a) u (drift N)) with y|y
  · exact Or.inr ⟨j,k,p,q,m,y⟩
  have a₀ : 0 ≤ fee N a H T i := by
    unfold fee cost
    exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (tax_nn ..))
  exact Or.inl (compare r (b r) (w.trans (mul_le_mul_of_nonneg_left y a₀)))

#print axioms compare
#print axioms short
end LocalLegendre.RunShiftGrid
