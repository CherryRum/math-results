import Conjectures.Goldbach.LocalLegendreRunTandemAtoms
import Conjectures.Goldbach.LocalLegendreRunTandemGrid

/-! A joint mean square in time and time difference, using the product and one factor as frequency indices. -/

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

theorem joint_mean (h : Block S P D) (t : 0 < T) (w : 0 < W) (z : 0 ≤ B)
    (m : ∀ n : ℕ, 1 ≤ n → n ≤ P*P → (n.divisors.card:ℝ) ≤ B)
    {f g : ℕ → ℂ} (hf : ∀ n ∈ S, ‖f n‖ ≤ C) (hg : ∀ n ∈ S, ‖g n‖ ≤ C) (hc : 0 ≤ C) :
    (∫ t in -T..T, ∫ v in -W..W, ‖tone S f (t+v)‖^2*‖tone S g t‖^2) ≤
      C^4 * budget P D (2*W) (2*T) B := by
  let J := S ×ˢ S
  have lim (a : ℕ) (i : a ∈ S) (b : ℕ) (j : b ∈ S) : a*b ∈ Icc 1 (P*P) :=
    mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp (h.sub i)).1 (mem_Icc.mp (h.sub j)).1,
      Nat.mul_le_mul (mem_Icc.mp (h.sub i)).2 (mem_Icc.mp (h.sub j)).2⟩
  have e (x y : ℕ × ℕ) (i : x ∈ J) (j : y ∈ J) :
      ‖amp f x * amp g y * (∫ t in -T..T,osc (gap x+gap y) t) *
          (∫ v in -W..W,osc (gap x) v)‖ ≤
        C^4 * (cap (2*W) P x.1 x.2 * cap (2*T) (P*P) (x.1*y.1) (x.2*y.2)) := by
    obtain ⟨a,b⟩ := mem_product.mp i
    obtain ⟨c,d⟩ := mem_product.mp j
    have lg (m n : ℕ) (u : m ∈ S) (v : n ∈ S) :
        log ((m*n:ℕ):ℝ) = log m + log n := by
      rw [Nat.cast_mul,Real.log_mul]
      · exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp (h.sub u)).1)
      · exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp (h.sub v)).1)
    have tr := oscillation t (lim _ a _ c) (lim _ b _ d)
    rw [lg _ _ b d,lg _ _ a c,show log x.2+log y.2-(log x.1+log y.1)=
      gap x+gap y by unfold gap;ring] at tr
    have wr := oscillation w (h.sub a) (h.sub b)
    have ce : ‖amp f x * amp g y‖ ≤ C^4 := by
      simp only [amp,norm_mul,RCLike.norm_conj]
      rw [show C^4=C*C*(C*C) by ring]
      gcongr
      · exact hf _ a
      · exact hf _ b
      · exact hg _ c
      · exact hg _ d
    rw [mul_assoc (amp f x * amp g y),norm_mul,norm_mul (∫ t in -T..T, osc (gap x+gap y) t),mul_comm (cap (2*W) P x.1 x.2)]
    exact mul_le_mul ce (mul_le_mul tr wr (norm_nonneg _) (cap_nn (by positivity) ..))
      (by positivity) (by positivity)
  apply le_trans (le_abs_self _)
  rw [←Real.norm_eq_abs,←Complex.norm_real,←intervalIntegral.integral_ofReal]
  simp_rw [←intervalIntegral.integral_ofReal,shear]
  rw [separate]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (grid h (by positivity : 0 ≤ 2*T)
    (by positivity : 0 ≤ 2*W) z m) (by positivity : 0 ≤ C^4))
  rw [sum_product]
  simp only [mul_sum]
  rw [←sum_product' (s:=S) (t:=S) (f:=fun a b =>
    ∑ c ∈ S,∑ d ∈ S,C^4*(cap (2*W) P a b*cap (2*T) (P*P) (a*c) (b*d)))]
  apply sum_le_sum
  intro x i
  rw [sum_product]
  exact sum_le_sum (fun c j => sum_le_sum (fun d l => e x (c,d) i (mem_product.mpr ⟨j,l⟩)))

#print axioms joint_mean
end LocalLegendre.RunTandem
