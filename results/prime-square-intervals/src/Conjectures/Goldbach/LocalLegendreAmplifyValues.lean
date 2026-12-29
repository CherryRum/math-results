import Conjectures.Goldbach.LocalLegendreAmplifyPower

/-! Separate the two length exponents from all logarithmic losses. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.Amplify
set_option maxHeartbeats 1300000

theorem value_bound {T P L σ C H R B Z : ℝ} {K a : ℕ}
    (t : 1 ≤ T) (p : 0 < P) (l : 1 ≤ L) (hlog : 1+Real.log (T+1) ≤ 2*L)
    (c : 0 < C) (h : 0 < H) (b : 0 ≤ B) (hb : B ≤ C*L^a*P^(1-2*σ))
    (hz : P^(2*(1-σ))+T*P^(4-6*σ) ≤ 5*Z)
    (v : R*(1/(64*L)^K)^6 ≤ 128*(H*L)*P*(1+Real.log (T+1))*(B*(1/(64*L)^K)^4+T*B^3)) :
    R ≤ (1280*H*(C+C^3)*64^(K*6))*L^(2+a*3+K*6)*Z := by
  let E := 1-2*σ
  have t' : 0 < T := by linarith
  have l' : 0 < L := by linarith
  have v4 : (1/(64*L)^K)^4 ≤ 1 := pow_le_one₀ (by positivity)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (one_le_pow₀ (by linarith : 1 ≤ 64*L)) |>.trans (by norm_num))
  have bp : P*(B+T*B^3) ≤ (C+C^3)*L^(a*3)*(5*Z) := by
    have eq₁ : P*P^E = P^(2*(1-σ)) := by
      rw [show 2*(1-σ)=1+E by dsimp [E]; ring,Real.rpow_add p,Real.rpow_one]
    have eq₂ : P*(P^E)^3 = P^(4-6*σ) := by
      rw [←Real.rpow_mul_natCast p.le,show 4-6*σ=1+E*(3:ℕ) by dsimp [E]; push_cast; ring,
        Real.rpow_add p,Real.rpow_one]
    calc
      _ ≤ P*(C*L^a*P^E+T*(C*L^a*P^E)^3) := by dsimp [E]; gcongr
      _ = C*L^a*(P*P^E)+C^3*L^(a*3)*(T*(P*(P^E)^3)) := by rw [pow_mul]; ring
      _ ≤ (C+C^3)*L^(a*3)*(P*P^E)+(C+C^3)*L^(a*3)*(T*(P*(P^E)^3)) := by
        have h1 : C ≤ C+C^3 := le_add_of_nonneg_right (by positivity)
        have h2 : C^3 ≤ C+C^3 := le_add_of_nonneg_left c.le
        have h3 : L^a ≤ L^(a*3) := pow_le_pow_right₀ l (by omega)
        gcongr
      _ ≤ _ := by
        rw [eq₁,eq₂,← mul_add]
        exact mul_le_mul_of_nonneg_left hz (by positivity)
  have f : B*(1/(64*L)^K)^4+T*B^3 ≤ B+T*B^3 := by
    simpa only [mul_one] using add_le_add_left (mul_le_mul_of_nonneg_left v4 b) (T*B^3)
  rw [div_pow,one_pow,←div_eq_mul_one_div,div_le_iff₀ (by positivity)] at v
  apply v.trans
  calc
    _ ≤ 128*(H*L)*P*(2*L)*(B+T*B^3)*((64*L)^K)^6 := by gcongr
    _ = 256*H*L^2*(P*(B+T*B^3))*((64*L)^K)^6 := by ring
    _ ≤ 256*H*L^2*((C+C^3)*L^(a*3)*(5*Z))*((64*L)^K)^6 := by gcongr
    _ = _ := by rw [←pow_mul,mul_pow,pow_add,pow_add]; ring

#print axioms value_bound
end LocalLegendre.Amplify
