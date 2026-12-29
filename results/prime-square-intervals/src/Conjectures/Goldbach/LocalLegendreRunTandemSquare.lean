import Conjectures.Goldbach.LocalLegendreRunTandemLines

/-! Use family sampling twice. The weights in the second application are the cell integrals in the first. -/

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

theorem double_sample (h : Boxes Y R H σ K)
    (b : ∀ u ∈ Set.Icc σ (σ+1), ∀ k ≤ 2, ∀ v ∈ Set.Icc σ (σ+1), ∀ l ≤ 2,
      ∑ j ∈ range R, slice H (level A P k u) j * slice H (level A P l v) j ≤ B) :
    ∑ j ∈ range R, (amount Y A P j)^2 ≤ (9*K)^2 * B := by
  simp only [sq]
  rw [mul_assoc (9*K)]
  have p (j : ℕ) : 0 ≤ amount Y A P j := sum_nonneg (fun _ _ => by positivity)
  apply family h _ p
  intro u i k e
  have nn : ∀ j, 0 ≤ slice H (level A P k u) j :=
    slice_nn (Nat.cast_nonneg _) (fun _ => sq_nonneg _)
  simp_rw [mul_comm (amount Y A P _)]
  exact family h _ nn (b u i k e)

theorem energy (y : Boxes Y R H σ K) (h : Block S P D)
    (s : ∀ n ∈ Icc 1 P, n ∉ S → A n = 0) (c : ∀ n ∈ S, ‖A n‖*(n:ℝ)^(-σ) ≤ C)
    (hc : 0 ≤ C) (t : 0 < T) (w : 0 < H) (r : edge H R ≤ T) (z : 0 ≤ B)
    (m : ∀ n : ℕ, 1 ≤ n → n ≤ P*P → (n.divisors.card:ℝ) ≤ B) :
    ∑ j ∈ range R, (amount Y A P j)^2 ≤
      (9*K)^2 * ((C*(1+log P)^2)^4 * budget P D (2*H) (2*T) B) := by
  apply double_sample y
  intro u i k e v j l f
  rw [level_eq h s,level_eq h s]
  apply (rectangle (Nat.cast_nonneg _) r ((tone_cont ..).norm.pow 2)
    ((tone_cont ..).norm.pow 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).trans
  exact joint_mean h t (Nat.cast_pos.mpr w) z m
    (fun _ a => loaded_le h c i.1 e a) (fun _ a => loaded_le h c j.1 f a) (by positivity)

def loadSq (Y : ℕ → Finset ℂ) (R : ℕ) := ∑ j ∈ range R, ((Y j).card:ℝ)^2

theorem observed (y : Boxes Y R H σ K) (h : Block S P D)
    (s : ∀ n ∈ Icc 1 P, n ∉ S → A n = 0) (c : ∀ n ∈ S, ‖A n‖*(n:ℝ)^(-σ) ≤ C)
    (hc : 0 ≤ C) (t : 0 < T) (w : 0 < H) (r : edge H R ≤ T) (z : 0 ≤ B)
    (m : ∀ n : ℕ, 1 ≤ n → n ≤ P*P → (n.divisors.card:ℝ) ≤ B) (vp : 0 ≤ V)
    (big : ∀ j ∈ range R, ∀ x ∈ Y j, V ≤ ‖dirichletPoly A P x‖) :
    loadSq Y R * V^4 ≤ (9*K)^2 * ((C*(1+log P)^2)^4 * budget P D (2*H) (2*T) B) := by
  apply le_trans _ (energy y h s c hc t w r z m)
  rw [loadSq,sum_mul]
  apply sum_le_sum
  intro j i
  have d := sum_le_sum (fun x q => pow_le_pow_left₀ vp (big j i x q) 2)
  rw [sum_const,nsmul_eq_mul] at d
  rw [show V^4=(V^2)^2 by ring,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) d 2

#print axioms double_sample
#print axioms energy
#print axioms observed
end LocalLegendre.RunTandem
