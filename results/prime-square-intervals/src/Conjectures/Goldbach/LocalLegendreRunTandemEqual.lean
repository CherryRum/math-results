import Conjectures.Goldbach.LocalLegendreRunTandemArith

/-! Treat exactly equal products once globally, using the ordinary divisor function. -/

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

variable {D : ℕ}

def cap (W : ℝ) (P a b : ℕ) := min W (fee W P a b)

theorem cap_nn (w : 0 ≤ W) (P a b : ℕ) : 0 ≤ cap W P a b :=
  le_min w (fee_nn w ..)

theorem equal_products (h : Block S P D) (i : a ∈ S) (j : c ∈ S) (t : 0 ≤ T)
    (w : 0 ≤ W) :
    ∑ b ∈ S, ∑ d ∈ S, cap W P a b * (if a*c=b*d then T else 0) ≤
      ((a*c).divisors.card:ℝ) * (W*T) := by
  let F := (S ×ˢ S).filter fun x => a*c=x.1*x.2
  have p : a*c ≠ 0 := (Nat.mul_pos (mem_Icc.mp (h.sub i)).1 (mem_Icc.mp (h.sub j)).1).ne'
  have e : F.card ≤ (a*c).divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x l
      exact Nat.mem_divisors.mpr ⟨⟨x.2,(mem_filter.mp l).2⟩,p⟩
    intro x l y r f
    have z : 0 < x.1 := (mem_Icc.mp (h.sub (mem_product.mp (mem_filter.mp l).1).1)).1
    have q := (mem_filter.mp r).2
    rw [←f] at q
    exact Prod.ext f (Nat.eq_of_mul_eq_mul_left z ((mem_filter.mp l).2.symm.trans q))
  simp only [mul_ite,mul_zero]
  rw [←sum_product',←sum_filter]
  have u := sum_le_sum (s:=F) (fun x _ =>
    mul_le_mul_of_nonneg_right (min_le_left W (fee W P a x.1)) t)
  rw [sum_const,nsmul_eq_mul] at u
  exact u.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (by positivity))

theorem diagonal (h : Block S P D) (t : 0 ≤ T) (w : 0 ≤ W) (z : 0 ≤ B)
    (m : ∀ n : ℕ, 1 ≤ n → n ≤ P*P → (n.divisors.card:ℝ) ≤ B) :
    ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, cap W P a b * (if a*c=b*d then T else 0) ≤
      (P:ℝ)^2 * B * W * T := by
  have q (a : ℕ) (i : a ∈ S) :
      ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, cap W P a b * (if a*c=b*d then T else 0) ≤
        ∑ _c ∈ S,B*(W*T) := by
    rw [sum_comm]
    apply sum_le_sum
    intro c j
    have u := mem_Icc.mp (h.sub i)
    have v := mem_Icc.mp (h.sub j)
    exact (equal_products h i j t w).trans (mul_le_mul_of_nonneg_right
      (m _ (Nat.mul_pos u.1 v.1) (Nat.mul_le_mul u.2 v.2)) (by positivity))
  apply (sum_le_sum q).trans
  simp only [sum_const,nsmul_eq_mul]
  have s : (S.card:ℝ) ≤ P := by exact_mod_cast count_size h
  rw [←mul_assoc,←sq]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s 2)
    (by positivity : 0 ≤ B*(W*T))).trans_eq (by ring)

#print axioms cap_nn
#print axioms equal_products
#print axioms diagonal
end LocalLegendre.RunTandem
