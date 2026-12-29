import Conjectures.Goldbach.LocalLegendreRunTandemHarmonic

/-! Summing over both signs of the determinant and over a single coordinate. -/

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

theorem axis_jump (h : Block S P D) (a : ℕ) :
    ∑ b ∈ S, jump P b a ≤ 2*P*(1+log P) := by
  have t := jump_sum (P:=P) (g:=1) (D:=1) S id (fun _ => a) (by decide)
    (fun _ i => (mem_Icc.mp (h.sub i)).2) (by simp)
  simp only [Nat.cast_one,mul_one] at t
  apply t
  intro k _ A _ e
  exact card_le_one.mpr (fun x i y j => (e x i).trans (e y j).symm)

theorem axis (h : Block S P D) (w : 0 ≤ W) :
    ∑ a ∈ S, ∑ b ∈ S, fee W P a b ≤ P*(W+4*P*(1+log P)) := by
  have l := Real.log_nonneg (show (1:ℝ) ≤ P by exact_mod_cast h.pos)
  simp only [fee,sum_add_distrib]
  have f : ∑ a ∈ S, ∑ b ∈ S, (if a=b then W else 0) ≤ (S.card:ℝ)*W := by
    apply le_of_eq
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl (fun a i => by simp [i])
  have r := sum_le_sum (fun a (_ : a ∈ S) => axis_jump h a)
  rw [sum_const,nsmul_eq_mul] at r
  rw [sum_comm (s:=S) (t:=S) (f:=fun a b => jump P a b)]
  apply (add_le_add f (add_le_add r r)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show (S.card:ℝ) ≤ P by exact_mod_cast count_size h) (by positivity : 0 ≤ W+4*(P:ℝ)*(1+log P)))
  exact le_of_eq (by ring)

theorem cross_jump (h : Block S P D) (i : a ∈ S) (_j : b ∈ S) :
    ∑ c ∈ S, ∑ d ∈ S, jump (P*P) (a*c) (b*d) ≤
      2*((P*P:ℕ):ℝ)*((D+1:ℕ):ℝ)*(1+log ((P*P:ℕ):ℝ)) := by
  rw [←sum_product' (f:=fun c d => jump (P*P) (a*c) (b*d))]
  apply jump_sum (S ×ˢ S) (fun x => a*x.1) (fun x => b*x.2)
    (Nat.gcd_pos_of_pos_left b (show 0 < a from (mem_Icc.mp (h.sub i)).1))
  · intro x l
    exact Nat.mul_le_mul (mem_Icc.mp (h.sub i)).2 (mem_Icc.mp (h.sub (mem_product.mp l).1)).2
  · intro x _
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) _)
  intro k _ F sub r
  exact fixed_difference h i b (k*a.gcd b) F (fun p u => ⟨(mem_product.mp (sub u)).2,r p u⟩)

theorem both_jumps (h : Block S P D) (i : a ∈ S) (j : b ∈ S) :
    ∑ c ∈ S, ∑ d ∈ S, (jump (P*P) (a*c) (b*d) + jump (P*P) (b*d) (a*c)) ≤
      4*(P:ℝ)^2*(D+1:ℝ)*(1+log ((P:ℝ)*P)) := by
  simp only [sum_add_distrib]
  have z := cross_jump h j i
  rw [sum_comm] at z
  apply (add_le_add (cross_jump h i j) z).trans_eq
  push_cast
  ring

#print axioms axis_jump
#print axioms axis
#print axioms cross_jump
#print axioms both_jumps
end LocalLegendre.RunTandem
