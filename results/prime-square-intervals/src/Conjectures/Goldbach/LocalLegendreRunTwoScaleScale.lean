import Conjectures.Goldbach.LocalLegendreAmplifyValues

/-! Balance detector length at absolute height T against the diameter of a translated window. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunTwoScale
set_option maxHeartbeats 2500000


def e : ℝ := 1/100000
def width (N : ℝ) : ℝ := N^(691/1000:ℝ)

structure Scales (N T : ℝ) : Prop where
  base : 1 ≤ N
  slack : 2 ≤ N^(1/10000:ℝ)
  lo : width N ≤ T
  hi : T ≤ N^(1+e)

theorem width_one {N : ℝ} (h : 1 ≤ N) : 1 ≤ width N :=
  Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 691/1000)

def middle (N : ℝ) (M : ℕ) :=
  ∃ k : ℕ, k ≤ 10000 ∧ N^(93/200:ℝ) ≤ (((2*M)^k:ℕ):ℝ) ∧
    (((2*M)^k:ℕ):ℝ) ≤ N^(59/100:ℝ)

theorem scaled_power :
    ∀ {N T M : ℝ}, Scales N T → T^(1/10000:ℝ) ≤ M →
      M ≤ 2*T^(9/10:ℝ) →
      (∀ k : ℕ, k ≤ 2 → M^k ≤ N^(93/100:ℝ) → ¬N^(79/100:ℝ) ≤ M^k) → ∃ k : ℕ, k ≤ 10000 ∧
        N^(93/200:ℝ) ≤ M^k ∧ M^k ≤ N^(1593/2000:ℝ) := by
  intro N T M h hlo hhi avoid
  have n := h.base
  have np : 0 < N := by linarith
  have t : 1 ≤ T := (width_one n).trans h.lo
  have b : N^(1/20000:ℝ) ≤ M := by
    apply le_trans _ ((Real.rpow_le_rpow (by unfold width; positivity) h.lo
      (by norm_num : (0:ℝ) ≤ 1/10000)).trans hlo)
    unfold width
    rw [← Real.rpow_mul np.le]
    exact Real.rpow_le_rpow_of_exponent_le n (by norm_num)
  have m := (Real.one_le_rpow n (by norm_num : (0:ℝ) ≤ 1/20000)).trans b
  have u : M ≤ N^(93/100:ℝ) := by
    apply hhi.trans
    apply (mul_le_mul h.slack (Real.rpow_le_rpow (zero_le_one.trans t) h.hi (by linarith [(show (1/10000:ℝ) ≤ 9/10 by norm_num)] : 0 ≤ (9/10:ℝ))) (by positivity) (by positivity)).trans
    rw [← Real.rpow_mul np.le,← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n (by unfold e;norm_num)
  have w : N^(93/200:ℝ) ≤ M^10000 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) b 10000)
    rw [← Real.rpow_mul_natCast np.le]
    exact Real.rpow_le_rpow_of_exponent_le n (by norm_num)
  have ex : ∃ k : ℕ, N^(93/200:ℝ) ≤ M^k := ⟨10000,w⟩
  let k := Nat.find ex
  refine ⟨k,Nat.find_min' ex w,Nat.find_spec ex,?_⟩
  by_cases hk : k ≤ 2
  · have t : M^k ≤ N^(93/100:ℝ) := by
      by_cases v : k ≤ 1
      · exact (pow_le_pow_right₀ m v).trans (by simpa using u)
      have a : M < N^(93/200:ℝ) := by
        simpa using (lt_of_not_ge (Nat.find_min ex (show 1 < k by omega)))
      apply (pow_le_pow_right₀ m hk).trans
      apply (pow_le_pow_left₀ (by linarith) a.le 2).trans
      rw [←Real.rpow_mul_natCast np.le]
      exact Real.rpow_le_rpow_of_exponent_le n (by push_cast;norm_num)
    exact (le_of_not_ge (avoid k hk t)).trans (Real.rpow_le_rpow_of_exponent_le n (by norm_num))
  have a : M^(k-1) < N^(93/200:ℝ) :=
    lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (M^(k-1))^3 := by rw [← pow_mul,←pow_mul];exact pow_le_pow_right₀ m (by omega)
    _ ≤ (N^(93/200:ℝ))^3 := pow_le_pow_left₀ (pow_nonneg (by linarith) _) a.le _
    _ ≤ _ := by
      rw [←Real.rpow_mul_natCast np.le,←Real.rpow_mul_natCast np.le]
      exact Real.rpow_le_rpow_of_exponent_le n (by push_cast;norm_num)


theorem ordinary {N T : ℝ} {M : ℕ} (h : Scales N T) (l : T^(1/10000:ℝ) ≤ 2*M)
    (r : (M:ℝ) ≤ T^(9/10:ℝ))
    (a : ∀ k : ℕ, k ≤ 2 → (2*(M:ℝ))^k ≤ N^(93/100:ℝ) → ¬N^(79/100:ℝ) ≤ (2*(M:ℝ))^k)
    (b : ¬middle N M) :
    ∃ k : ℕ, k ≤ 10000 ∧ N^(59/100:ℝ) ≤ (2*(M:ℝ))^k ∧
      (2*(M:ℝ))^k ≤ N^(1593/2000:ℝ) := by
  obtain ⟨k,m,s,g⟩ := scaled_power h l (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 2)) a
  refine ⟨k,m,le_of_not_ge (fun z => b ⟨k,m,?_,?_⟩),g⟩
  · push_cast; exact s
  · push_cast; exact z

theorem endpoints {N T P σ : ℝ} (h : Scales N T) (p : 1 ≤ P)
    (s : σ ∈ Set.Icc (61/100:ℝ) 1)
    (a : N^(59/100:ℝ) ≤ P) (b : P ≤ N^(1593/2000:ℝ)) :
    1+Real.log P ≤ 5*(1+Real.log T) ∧
    P^(2*(1-σ)) ≤ N^(1593/1000*(1-σ)) ∧
    (3/4 ≤ σ → width N*P^(4-6*σ) ≤ N^(1593/1000*(1-σ))) ∧
    (σ ≤ 3/4 → width N*P^(1-2*σ) ≤ N^(1593/1000*(1-σ))) := by
  have n := h.base
  have np : 0 < N := by linarith
  have hP : 0 < P := by linarith
  have lo := sub_nonneg.mpr s.2
  refine ⟨?_,?_,?_,?_⟩
  · have hlog := Real.log_le_log hP b
    have ht := Real.log_le_log (by unfold width; positivity) h.lo
    unfold width at ht
    rw [Real.log_rpow np] at hlog ht
    linarith [Real.log_nonneg n]
  · apply (Real.rpow_le_rpow hP.le b (by positivity : 0 ≤ 2*(1-σ))).trans
    rw [← Real.rpow_mul np.le]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith)
  · intro v
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) a
      (show 4-6*σ ≤ 0 by linarith)) (zero_le_one.trans (width_one n))).trans
    unfold width
    rw [← Real.rpow_mul np.le, ← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith)
  · intro v
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) a
      (show 1-2*σ ≤ 0 by linarith [s.1])) (zero_le_one.trans (width_one n))).trans
    unfold width
    rw [← Real.rpow_mul np.le, ← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith)

#print axioms width_one
#print axioms scaled_power
#print axioms ordinary
#print axioms endpoints
end LocalLegendre.RunTwoScale
