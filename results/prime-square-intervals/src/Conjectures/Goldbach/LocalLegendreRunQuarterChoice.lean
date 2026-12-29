import Conjectures.Goldbach.LocalLegendreRunQuarterScale

/-! Convert a plan in real logarithms to exact integral powers, uniformly in the height. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunQuarter
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def suitable (N : ℝ) (M : ℕ) (d : ℝ) : Prop :=
  ∃ (k l : ℕ) (p q : ℝ), k ≤ 20000 ∧ l ≤ 20000 ∧ fits p q d ∧
    (((2*M)^k:ℕ):ℝ) = N^p ∧ (((2*M)^l:ℕ):ℝ) = N^q

def joint (N : ℝ) (M : ℕ) (d : ℝ) : Prop :=
  24/100 ≤ d ∧ ∃ k : ℕ, k ≤ 3 ∧ N^(79/100:ℝ) ≤ (((2*M)^k:ℕ):ℝ) ∧
    (((2*M)^k:ℕ):ℝ) ≤ N^(1983/2000:ℝ)

theorem choose {N T : ℝ} {M : ℕ} (h : Scales N T)
    (l : T^(1/10000:ℝ) ≤ 2*M) (r : (M:ℝ) ≤ T^(51/100:ℝ)) (d : ℝ) :
    suitable N M d ∨ joint N M d := by
  obtain ⟨a,i,j,u⟩ := block_scale h l (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 2))
  have n := h.base
  have powers (k : ℕ) : (((2*M)^k:ℕ):ℝ) = N^((k:ℝ)*a) := by
    push_cast
    rw [u,mul_comm (k:ℝ),Real.rpow_mul_natCast (zero_le_one.trans n)]
  rcases cover i j with ⟨k,m,b,c,e⟩|⟨k,b,c,e⟩
  · exact Or.inl ⟨k,m,_,_,b,c,Or.inl e,powers k,powers m⟩
  rcases le_total d (24/100) with x|x
  · exact Or.inl ⟨k,k,_,_,by omega,by omega,Or.inr ⟨⟨rfl,c,e⟩,x⟩,powers k,powers k⟩
  exact Or.inr ⟨x,k,b,(Real.rpow_le_rpow_of_exponent_le n c).trans_eq (powers k).symm,
    (powers k).trans_le (Real.rpow_le_rpow_of_exponent_le n e)⟩

theorem logs {p q N T d : ℝ} (h : Scales N T) (f : fits p q d) :
    1+log (N^p) ≤ 5*(1+log T) ∧ 1+log (N^q) ≤ 5*(1+log T) := by
  have n := h.base
  have np := zero_lt_one.trans_le n
  have w := Real.log_le_log (by unfold width; positivity) h.lo
  have g : p ≤ 2 ∧ q ≤ 2 := by
    rcases f with ⟨i,j,k,l⟩|⟨⟨i,j,k⟩,_⟩ <;> constructor <;> linarith
  unfold width at w
  rw [Real.log_rpow np] at w
  rw [Real.log_rpow np,Real.log_rpow np]
  have a := Real.log_nonneg n
  constructor <;> linarith only [a,w,mul_le_mul_of_nonneg_right g.1 a,mul_le_mul_of_nonneg_right g.2 a]

#print axioms choose
#print axioms logs
end LocalLegendre.RunQuarter
