import Conjectures.Goldbach.LocalLegendreAmplifyValues

/-! Balance detector length at absolute height T against the diameter of a translated window. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.Locality
set_option maxHeartbeats 1300000


def e : ℝ := 1/100000
def width (N : ℝ) : ℝ := N^(1001/2000:ℝ)

structure Scales (N T : ℝ) : Prop where
  base : 1 ≤ N
  slack : 2 ≤ N^(1/10000:ℝ)
  lo : width N ≤ T
  hi : T ≤ N^(1+e)

theorem width_one {N : ℝ} (h : 1 ≤ N) : 1 ≤ width N :=
  Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 1001/2000)

/-- Detector height, powered block length and the resulting local density exponent. -/
structure Level where
  line : ℝ
  detect : ℝ
  top : ℝ
  rate : ℝ
  line_lo : 7/10 ≤ line
  detect_lo : 1/10000 ≤ detect
  detect_hi : detect ≤ 1
  gap : 1/6 + 2/10000 ≤ detect*(line-1/2)
  amp : 1/10000 + (1+e)*detect ≤ top
  top_lo : 3/5 ≤ top
  top_hi : top ≤ 1
  price : 2*top ≤ rate
  rate_lo : 159/100 ≤ rate

def nearLevel : Level :=
  ⟨143/200,79/100,159/200,159/100,by norm_num,by norm_num,by norm_num,by norm_num,
    by unfold e; norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

def deepLevel : Level :=
  ⟨351/500,827/1000,207/250,207/125,by norm_num,by norm_num,by norm_num,by norm_num,
    by unfold e; norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem scaled_power (cfg : Level) :
    ∃ K : ℕ, ∀ {N T M : ℝ}, Scales N T → T^(1/10000:ℝ) ≤ M →
      M ≤ 2*T^cfg.detect → ∃ k : ℕ, k ≤ K ∧
        N^(3/10:ℝ) ≤ M^k ∧ M^k ≤ N^cfg.top := by
  refine ⟨7500,?_⟩
  intro N T M h hlo hhi
  have n := h.base
  have np : 0 < N := by linarith
  have t : 1 ≤ T := (width_one n).trans h.lo
  have b : N^(1/25000:ℝ) ≤ M := by
    apply le_trans _ ((Real.rpow_le_rpow (by unfold width; positivity) h.lo
      (by norm_num : (0:ℝ) ≤ 1/10000)).trans hlo)
    unfold width
    rw [← Real.rpow_mul np.le]
    exact Real.rpow_le_rpow_of_exponent_le n (by norm_num)
  have m := (Real.one_le_rpow n (by norm_num : (0:ℝ) ≤ 1/25000)).trans b
  have u : M ≤ N^cfg.top := by
    apply hhi.trans
    apply (mul_le_mul h.slack (Real.rpow_le_rpow (zero_le_one.trans t) h.hi (by linarith [cfg.detect_lo] : 0 ≤ cfg.detect)) (by positivity) (by positivity)).trans
    rw [← Real.rpow_mul np.le,← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n cfg.amp
  have w : N^(3/10:ℝ) ≤ M^7500 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) b 7500)
    rw [← Real.rpow_mul_natCast np.le]
    exact Real.rpow_le_rpow_of_exponent_le n (by norm_num)
  have ex : ∃ k : ℕ, N^(3/10:ℝ) ≤ M^k := ⟨7500,w⟩
  let k := Nat.find ex
  refine ⟨k,Nat.find_min' ex w,Nat.find_spec ex,?_⟩
  by_cases hk : k ≤ 1
  · exact (pow_le_pow_right₀ m hk).trans (by simpa using u)
  have a : M^(k-1) < N^(3/10:ℝ) :=
    lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  calc
    _ ≤ (M^(k-1))^2 := by rw [← pow_mul]; exact pow_le_pow_right₀ m (by omega)
    _ ≤ (N^(3/10:ℝ))^2 := pow_le_pow_left₀ (pow_nonneg (by linarith) _) a.le _
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast np.le]
      exact Real.rpow_le_rpow_of_exponent_le n (by push_cast; linarith [cfg.top_lo])

theorem scaled_ends (cfg : Level) {N T P σ : ℝ} (h : Scales N T) (p : 1 ≤ P)
    (s : σ ∈ Set.Icc cfg.line 1)
    (a : N^(3/10:ℝ) ≤ P) (b : P ≤ N^cfg.top) :
    1+Real.log P ≤ 5*(1+Real.log T) ∧
    P^(2*(1-σ))+width N*P^(4-6*σ) ≤ 5*N^(cfg.rate*(1-σ)) := by
  have n := h.base
  have np : 0 < N := by linarith
  have hP : 0 < P := by linarith
  have lo := sub_nonneg.mpr s.2
  constructor
  · have hlog := Real.log_le_log hP b
    have ht := Real.log_le_log (by unfold width; positivity) h.lo
    unfold width at ht
    rw [Real.log_rpow np] at hlog ht
    linarith [Real.log_nonneg n,mul_le_mul_of_nonneg_right cfg.top_hi (Real.log_nonneg n)]
  have hb : P^(2*(1-σ)) ≤ N^(cfg.rate*(1-σ)) := by
    apply (Real.rpow_le_rpow hP.le b (by positivity : 0 ≤ 2*(1-σ))).trans
    rw [← Real.rpow_mul np.le]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith [mul_le_mul_of_nonneg_right cfg.price lo])
  have ha : width N*P^(4-6*σ) ≤ N^(cfg.rate*(1-σ)) := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) a
      (show 4-6*σ ≤ 0 by linarith [s.1,cfg.line_lo])) (zero_le_one.trans (width_one n))).trans
    unfold width
    rw [← Real.rpow_mul np.le, ← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith [s.1,cfg.line_lo,mul_le_mul_of_nonneg_right cfg.rate_lo lo])
  linarith [show 0 < N^(cfg.rate*(1-σ)) by positivity]

#print axioms scaled_power
#print axioms scaled_ends
end LocalLegendre.Locality
