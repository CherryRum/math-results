import Conjectures.Goldbach.LocalLegendreRunCurveBoxPhase

/-! The two orientations of a positive product difference have the same real contribution. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunCurveBox
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {l r h e q A B a b c D M : ℕ} {X Y : Finset ℕ} {v s : ℝ}

open RunShiftGrid (prod realPhase phase Quad corr shell gap allPairs)

theorem as_cos {x y : ℕ} (p : 0 < x) (q : 0 < y) (v : ℝ) :
    (phase v x * conj (phase v y)).re = cos (v*(log x-log y)) := by
  have j (b : ℕ) (i : 0 < b) :
      phase v b = Complex.exp (-((v*log b:ℝ):ℂ)*Complex.I) := by
    rw [phase,Complex.cpow_def_of_ne_zero (by exact_mod_cast i.ne' : (b:ℂ) ≠ 0)]
    rw [Complex.ofReal_mul, Complex.ofReal_log (Nat.cast_nonneg _),Complex.ofReal_natCast]
    congr 1
    ring
  rw [j x p,j y q,←Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,
    ←Complex.exp_add,show -((v*log x:ℝ):ℂ)*Complex.I + -((v*log y:ℝ):ℂ)* -Complex.I =
      ((-(v*(log x-log y)):ℝ):ℂ)*Complex.I by push_cast;ring, Complex.exp_ofReal_mul_I_re,cos_neg]

theorem symmetric (v : ℝ) (w : Quad) : realPhase v w.swap = realPhase v w := by
  unfold realPhase
  simp only [Prod.fst_swap,Prod.snd_swap,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def plus (h : ℕ) (v : ℝ) (w : Quad) :=
  if prod w.2 = prod w.1 + h then realPhase v w else 0

theorem oriented (l r : ℕ) (p : 0 < h) (v : ℝ) :
    corr l r h v = 2 * ∑ w ∈ allPairs l r, plus h v w := by
  have d : ∑ w ∈ allPairs l r, plus h v w.swap = ∑ w ∈ allPairs l r, plus h v w := by
    apply sum_nbij' Prod.swap Prod.swap
    · exact fun _ i => mem_product.mpr (mem_product.mp i).symm
    · exact fun _ i => mem_product.mpr (mem_product.mp i).symm
    all_goals intros; rfl
  rw [corr,shell,sum_filter,two_mul,←d]
  conv_rhs => lhs;rw [d]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro w _
  simp only [plus,symmetric,Prod.fst_swap,Prod.snd_swap,gap]
  have ind (a b : ℕ) (t : ℝ) :
      (if a-b+(b-a) = h then t else 0) =
        (if b=a+h then t else 0) + (if a=b+h then t else 0) := by
    split_ifs <;> first | omega | ring
  exact ind _ _ _

#print axioms as_cos
#print axioms symmetric
#print axioms oriented
end LocalLegendre.RunCurveBox
