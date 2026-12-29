import Conjectures.Goldbach.LocalLegendreAmplifyScale

/-! Choose a bounded integral power separately on each block. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.Amplify
set_option maxHeartbeats 1300000

theorem choose_power {e : ℝ} (h : valid e) :
    ∃ K : ℕ, ∀ {T N d : ℝ}, 1 ≤ T → d ≤ 21/100 → T^(short e) ≤ N →
      N ≤ 2*T^(lengthExp e d) → ∃ k : ℕ, k ≤ K ∧
        T^(lower e) ≤ N^k ∧ N^k ≤ 4*T^(2*lengthExp e d) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / short e)
  refine ⟨K,?_⟩
  intro T N d hT hd hlo hhi
  obtain ⟨p,a,_,q,b,c⟩ := length_range h hd
  have t : 0 < T := by linarith
  have n := (Real.one_le_rpow hT p.le).trans hlo
  have w : T^(lower e) ≤ N^K := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hlo K)
    rw [← Real.rpow_mul_natCast t.le]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith [(div_lt_iff₀ p).mp hK])
  have ex : ∃ k : ℕ, T^(lower e) ≤ N^k := ⟨K,w⟩
  let k := Nat.find ex
  refine ⟨k,Nat.find_min' ex w,Nat.find_spec ex,?_⟩
  by_cases hk : k ≤ 2
  · apply (pow_le_pow_right₀ n hk).trans
    apply (pow_le_pow_left₀ (by linarith) hhi 2).trans
    rw [mul_pow,← Real.rpow_mul_natCast t.le]
    push_cast
    exact le_of_eq (by ring_nf)
  have m : N^(k-1) < T^(lower e) :=
    lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  have R : (N^k)^2 ≤ (T^(2*lengthExp e d))^2 := by
    calc
      _ ≤ (N^(k-1))^3 := by
        rw [← pow_mul,← pow_mul]
        exact pow_le_pow_right₀ n (by omega)
      _ ≤ (T^(lower e))^3 := pow_le_pow_left₀ (pow_nonneg (by linarith) _) m.le _
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast t.le,← Real.rpow_mul_natCast t.le]
        apply Real.rpow_le_rpow_of_exponent_le hT
        push_cast
        linarith
  have f := le_of_sq_le_sq R (by positivity)
  linarith [show 0 < T^(2*lengthExp e d) by positivity]

theorem endpoint_bounds {e T P σ : ℝ} (h : valid e) (t : 1 ≤ T) (p : 1 ≤ P)
    (s : σ ∈ Set.Icc (79/100:ℝ) 1)
    (a : T^(lower e) ≤ P) (b : P ≤ 4*T^(2*lengthExp e (1-σ))) :
    1+Real.log P ≤ 5*(1+Real.log T) ∧
    P^(2*(1-σ))+T*P^(4-6*σ) ≤ 5*T^(rate e (1-σ)) := by
  have hT : 0 < T := by linarith
  have hP : 0 < P := by linarith
  have lo := sub_nonneg.mpr s.2
  have hi : 1-σ ≤ 21/100 := by linarith [s.1]
  obtain ⟨_,_,u,_⟩ := length_range h hi
  obtain ⟨r,r',_⟩ := rate_bounds h lo hi
  rw [sub_sub_cancel] at r'
  constructor
  · have hlog := Real.log_le_log hP b
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hT] at hlog
    nlinarith [Real.log_nonneg t,Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  have hb : P^(2*(1-σ)) ≤ 4*T^(rate e (1-σ)) := by
    apply (Real.rpow_le_rpow hP.le b (by positivity : 0 ≤ 2*(1-σ))).trans
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hT.le]
    apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le t r) (by positivity) (by norm_num)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (show 2*(1-σ) ≤ 1 by linarith [s.1])
  have ha : T*P^(4-6*σ) ≤ T^(rate e (1-σ)) := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) a
      (show 4-6*σ ≤ 0 by linarith [s.1])) hT.le).trans
    rw [← Real.rpow_mul hT.le, mul_comm, ← Real.rpow_add_one (ne_of_gt hT)]
    exact Real.rpow_le_rpow_of_exponent_le t (by linarith)
  linarith

#print axioms choose_power
#print axioms endpoint_bounds
end LocalLegendre.Amplify
