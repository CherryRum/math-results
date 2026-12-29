import Conjectures.Goldbach.LocalLegendreRunLoopDyad

/-! Transfer the logarithmic and divisor losses at the critical length to a fixed power threshold. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunLoop
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

open RunFifth (Packet Critical Crowd)
open RunFifth.Pairs (height)
open RunFlex.Pairs (slack Room room)
open RunShiftGrid (phase profile sample)
variable {N : ℝ} {T M P : ℕ} {A : ℕ → ℂ} {Z : Finset ℂ} {σ : ℝ} {J : Finset ℕ}

def Level (N : ℝ) (P : ℕ) :=
  N^(7963/10000:ℝ) ≤ P ∧ (P:ℝ) ≤ N^(8042/10000:ℝ)

theorem level (s : Room N) (r : Critical N M σ) (a : M^2 ≤ P) (b : 2*P ≤ (2*M)^2) :
    Level N P := by
  have np := zero_lt_one.trans_le s.base
  have h : (P:ℝ) ≤ (((2*M)^2:ℕ):ℝ) := by exact_mod_cast (show P ≤ (2*M)^2 by omega)
  refine ⟨?_,h.trans r.2.2.2⟩
  have c : (4:ℝ) ≤ N^(1/10000:ℝ) := (show (4:ℝ) ≤ slack N by linarith [s.big]).trans
    (Real.rpow_le_rpow_of_exponent_le s.base (by norm_num))
  have t := r.2.2.1
  have u : (M:ℝ)^2 ≤ P := by exact_mod_cast a
  push_cast at t
  have e := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ N^(7963/10000:ℝ))
  rw [←Real.rpow_add np,show (7963/10000:ℝ)+1/10000=7964/10000 by norm_num] at e
  linarith only [u,t,e]

theorem base (n : 1 ≤ N) (h : Level N P) : 1 ≤ (P:ℝ) :=
  (Real.one_le_rpow n (by norm_num : (0:ℝ) ≤ 7963/10000)).trans h.1

theorem threshold (s : Room N) (h : Level N P) :
    2 * slack N^8 * (P:ℝ)^(743/1000:ℝ) ≤ (P:ℝ)^(7435/10000:ℝ) := by
  have np := zero_lt_one.trans_le s.base
  have sp := s.big
  have pp := zero_lt_one.trans_le (base s.base h)
  have u : 2*slack N^8 ≤ (P:ℝ)^(5/10000:ℝ) := by
    have e : 2*slack N^8 ≤ slack N^9 := by
      rw [pow_succ (slack N) 8, mul_comm (slack N^8)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    apply e.trans
    apply le_trans _ (Real.rpow_le_rpow (by positivity) h.1 (by norm_num : (0:ℝ) ≤ 5/10000))
    unfold slack
    rw [←Real.rpow_mul_natCast np.le,←Real.rpow_mul np.le]
    exact Real.rpow_le_rpow_of_exponent_le s.base (by norm_num)
  apply (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (P:ℝ)^(743/1000:ℝ))).trans_eq
  rw [←Real.rpow_add pp]
  norm_num

theorem scale_large (s : Room N) (h : Level N P) (b : 2*P ≤ (2*M)^2) {X : ℝ}
    (t : ((((2*M:ℕ):ℝ)^(7435/10000:ℝ)/slack N^2)^2)/2 ≤ X) :
    (P:ℝ)^(743/1000:ℝ) ≤ X/slack N^4 := by
  have sp : 0 < slack N := by linarith only [s.big]
  have z : (P:ℝ) ≤ ((2*M:ℕ):ℝ)^2 := by exact_mod_cast (show P ≤ (2*M)^2 by omega)
  have g := (threshold s h).trans (Real.rpow_le_rpow (by positivity) z (by norm_num))
  rw [←Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm ((↑(2:ℕ)):ℝ),
    Real.rpow_mul_natCast (Nat.cast_nonneg _)] at g
  rw [div_pow,div_div,div_le_iff₀ (by positivity)] at t
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (slack N^2)^2 * 2)
  apply le_trans _ ((g.trans t))
  exact le_of_eq (by ring)

theorem normalized_bound (s : Room N) (r : Critical N M σ) {U : Finset ℕ}
    (v : U ⊆ Icc P (2*P)) (b : 2*P ≤ (2*M)^2) (h : 1 ≤ P) {f : ℕ → ℂ}
    (coef : ∀ n ∈ Icc 1 ((2*M)^2), ‖f n‖ ≤ (n.divisors.card:ℝ)^(2*2)) :
    ∀ n, ‖normalized N U f n‖ ≤ 1 := by
  intro n
  unfold normalized
  split
  · rename_i i
    obtain ⟨l,t⟩ := mem_Icc.mp (v i)
    have q : (n:ℝ) ≤ N^2 := by
      apply (Nat.cast_le.mpr (t.trans b)).trans
      apply r.2.2.2.trans
      exact (Real.rpow_le_rpow_of_exponent_le s.base (by norm_num : (8042/10000:ℝ) ≤ 2)).trans_eq
        (Real.rpow_two N)
    have e := s.div n (h.trans l) q
    have sp : 0 < slack N := by linarith only [s.big]
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp,
      div_le_one (by positivity)]
    exact (coef n (mem_Icc.mpr ⟨h.trans l,t.trans b⟩)).trans (pow_le_pow_left₀ (by positivity) e 4)
  simp

#print axioms level
#print axioms base
#print axioms threshold
#print axioms scale_large
#print axioms normalized_bound
end LocalLegendre.RunLoop
