import Conjectures.Goldbach.LocalLegendreRunShiftGridPure
import Conjectures.Goldbach.LocalLegendreRunShiftGridTriangle

/-! A signed finite sum of neighboring products forced by any packet detected by a Riesz block. -/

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

variable {X i D : ℕ} {Y u W L V σ δ : ℝ} {S : Finset ℂ}

theorem endpoints {b d : ℕ} (w : b ∈ Icc (first X i) (last Y i)) (g : d ∈ Icc 1 X) :
    2^i ≤ ((first X i-1)/d+1)*X ∧ b/d ≤ edge i := by
  have f := (Nat.div_lt_iff_lt_mul (mem_Icc.mp g).1).mp
    (Nat.lt_succ_self ((first X i-1)/d))
  change first X i-1 < ((first X i-1)/d+1)*d at f
  have v : 2^i ≤ first X i := le_max_right ..
  exact ⟨(show 2^i ≤ ((first X i-1)/d+1)*d by omega).trans
    (Nat.mul_le_mul_left _ (mem_Icc.mp g).2),(Nat.div_le_self ..).trans (support w).2.2.1⟩

def cost (X i D : ℕ) (W L : ℝ) :=
  2*L*(72*X)^4 * (1296*tax (⌊W⌋₊+1) (edge i*edge i+D))

theorem reduction (x : 1 ≤ X) (h : first X i ≤ last Y i) (v : 0 ≤ V)
    (z : 0 ≤ δ) (e : δ ≤ 1/2)
    (spacing : ((⌊W⌋₊+1:ℕ):ℝ)*D*X^2 ≤ δ * ((2^i:ℕ):ℝ)^2)
    (box : ∀ z ∈ S, |z.re| ≤ 1 ∧ σ ≤ z.re ∧ u ≤ z.im ∧ z.im ≤ u+W)
    (unit : ∀ r : ℝ, ((S.filter (fun z => r ≤ z.im ∧ z.im ≤ r+1)).card:ℝ) ≤ L)
    (large : ∀ z ∈ S, V ≤ ‖dirichletPoly (coeff X Y i) (edge i) z‖) :
    ∃ l r : ℕ, 1 ≤ l ∧ 2^i ≤ l*X ∧ r ≤ edge i ∧
      (S.card:ℝ)*((edge i:ℝ)^σ * V)^4 * D^2 ≤ cost X i D W L * pairSum l r D u δ := by
  obtain ⟨b,m,d,t,k⟩ := pure x h v box unit large
  let l := (first X i-1)/d+1
  let r := b/d
  have a : 1 ≤ l := Nat.succ_pos _
  obtain ⟨f,g⟩ := endpoints m t
  refine ⟨l,r,a,f,g,?_⟩
  have j : ((⌊W⌋₊+1:ℕ):ℝ)*D ≤ δ * ((l*l:ℕ):ℝ) := by
    have xp : (0:ℝ) < X := by exact_mod_cast x
    apply le_of_mul_le_mul_right _ (pow_pos xp 2)
    apply spacing.trans
    have j : ((2^i:ℕ):ℝ) ≤ (l:ℝ)*X := by exact_mod_cast f
    rw [Nat.cast_mul,←sq,mul_assoc δ,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) j 2) z
  have top : 1 ≤ edge i*edge i+D := Nat.one_le_iff_ne_zero.mpr (by unfold edge;positivity)
  have bound := Nat.add_le_add_right (Nat.mul_le_mul g g) D
  have q := slide (u := u) a top bound z e j
  rw [exact_pairs a bound] at q
  have n : 0 ≤ L := (Nat.cast_nonneg _).trans (unit 0)
  apply (mul_le_mul_of_nonneg_right k (sq_nonneg (D:ℝ))).trans
  unfold cost
  rw [mul_assoc (2*L*(72*X)^4),mul_comm (fourth ..),mul_assoc (2*L*(72*X)^4)]
  exact mul_le_mul_of_nonneg_left q (by positivity)

#print axioms endpoints
#print axioms reduction
end LocalLegendre.RunShiftGrid
