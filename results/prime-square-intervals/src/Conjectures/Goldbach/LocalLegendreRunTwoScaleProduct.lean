import Conjectures.Goldbach.LocalLegendreRunTwoScaleScale

/-! Pair a short-strip estimate at a given power with a full-height estimate at twice that power. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunTwoScale
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def rateAt (σ : ℝ) := if σ ≤ 3/4 then 1-2*σ else 4-6*σ

def cost (W P σ : ℝ) := max (P^(2*(1-σ))) (W*P^(rateAt σ))

theorem cost_nonneg {W P : ℝ} (p : 0 ≤ P) (σ : ℝ) : 0 ≤ cost W P σ :=
  (Real.rpow_nonneg p _).trans (le_max_left ..)

theorem rate_mean (σ : ℝ) : rateAt σ ≤ 1-2*σ := by
  unfold rateAt
  split <;> linarith

theorem corner {N P x y b : ℝ} (n : 1 ≤ N)
    (l : N^(93/200:ℝ) ≤ P) (r : P ≤ N^(59/100:ℝ))
    (a : x+93/200*y ≤ b) (c : x+59/100*y ≤ b) : N^x*P^y ≤ N^b := by
  have np := zero_lt_one.trans_le n
  rcases le_total 0 y with h|h
  · apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ((Real.rpow_nonneg np.le _).trans l) r h)
      (by positivity : 0 ≤ N^x)).trans
    rw [← Real.rpow_mul np.le,← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n c
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) l h)
    (by positivity : 0 ≤ N^x)).trans
  rw [← Real.rpow_mul np.le,← Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le n a

theorem mixed_cost {N T P σ : ℝ} (h : Scales N T)
    (s : σ ∈ Set.Icc (61/100:ℝ) (84/100))
    (l : N^(93/200:ℝ) ≤ P) (r : P ≤ N^(59/100:ℝ)) :
    cost (width N) P σ * cost T (P^2) σ ≤ N^(399/100*(1-σ)) := by
  have n := h.base
  have np := zero_lt_one.trans_le n
  have p : 1 ≤ P := (Real.one_le_rpow n (by norm_num : (0:ℝ) ≤ 93/200)).trans l
  have pp := zero_lt_one.trans_le p
  have b : cost T (P^2) σ ≤
      max (P^(4*(1-σ))) (N^(1+e)*P^(2*(1-2*σ))) := by
    have tp := (width_one n).trans h.lo
    unfold cost
    rw [← Real.rpow_natCast_mul pp.le,← Real.rpow_natCast_mul pp.le]
    push_cast
    rw [show (2:ℝ)*(2*(1-σ)) = 4*(1-σ) by ring]
    exact max_le_max le_rfl (mul_le_mul h.hi (Real.rpow_le_rpow_of_exponent_le p
      (mul_le_mul_of_nonneg_left (rate_mean σ) (by norm_num))) (by positivity) (by positivity))
  apply (mul_le_mul_of_nonneg_left b (cost_nonneg pp.le _)).trans
  unfold cost width
  rw [max_mul_of_nonneg _ _ (by positivity : 0 ≤
    max (P^(4*(1-σ))) (N^(1+e)*P^(2*(1-2*σ)))),
    mul_max_of_nonneg _ _ (by positivity : 0 ≤ P^(2*(1-σ))),
    mul_max_of_nonneg _ _ (by positivity : 0 ≤ N^(691/1000:ℝ)*P^(rateAt σ))]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [← Real.rpow_add pp]
    simpa only [Real.rpow_zero,one_mul] using
      (corner (x:=0) (y:=2*(1-σ)+4*(1-σ)) (b:=399/100*(1-σ)) n l r
        (by linarith [s.2]) (by linarith [s.2]))
  · rw [mul_left_comm,← Real.rpow_add pp]
    apply corner n l r <;> unfold e <;> linarith [s.1,s.2]
  · rw [mul_assoc,← Real.rpow_add pp]
    apply corner n l r <;> unfold rateAt <;> split <;> linarith [s.1,s.2]
  rw [mul_mul_mul_comm,← Real.rpow_add pp,← Real.rpow_add np]
  apply corner n l r <;> unfold e rateAt <;> split <;> linarith [s.1,s.2]

#print axioms cost_nonneg
#print axioms rate_mean
#print axioms corner
#print axioms mixed_cost
end LocalLegendre.RunTwoScale
