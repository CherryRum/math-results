import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Group.Integral
noncomputable section
namespace LocalLegendre.RunKaze
open Finset Real Filter MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {N k j i n : ℕ} {a b r A B x y z u v h C D M : ℝ}
variable {φ ψ f g : ℝ → ℝ} {S : Finset ℕ} {p w : ℕ → ℝ}

structure Shape (φ : ℝ → ℝ) (h : ℝ) : Prop where
  pos : 0 < h
  cont : Continuous φ
  nonneg : ∀ t, 0 ≤ φ t
  support : ∀ t, h ≤ |t| → φ t = 0
  mass : (∫ t, φ t) = 1

theorem Shape.away (s : Shape φ h) {t : ℝ} (e : t ∉ Set.Ioc (-h) h) : φ t = 0 := by
  refine s.support t ?_
  rw [le_abs]
  simp only [Set.mem_Ioc] at e
  by_cases g : h ≤ t
  · exact Or.inl g
  exact Or.inr (by linarith only [not_lt.mp (fun d => e ⟨d,(not_le.mp g).le⟩)])

theorem Shape.area (s : Shape φ h) : (∫ t in Set.Ioc (-h) h, φ t) = 1 :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ e => s.away e).trans s.mass

def smooth (S : Finset ℕ) (p w : ℕ → ℝ) (φ : ℝ → ℝ) (t : ℝ) :=
  ∑ i ∈ S, w i * φ (t-p i)

theorem smooth_cont (c : Continuous φ) (S : Finset ℕ) (p w : ℕ → ℝ) :
    Continuous (smooth S p w φ) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (c.comp (continuous_id.sub continuous_const))

theorem commute_one (s : Shape φ A) (t : Shape ψ B) (x y : ℝ) :
    (∫ v in Set.Ioc (-B) B, ψ v * φ (x-v-y)) =
      ∫ v in Set.Ioc (-A) A, φ v * ψ (x-v-y) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun v h => by rw [t.away h,zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun v h => by rw [s.away h,zero_mul])]
  rw [← integral_sub_left_eq_self (fun v => ψ v * φ (x-v-y)) volume (x-y)]
  exact integral_congr_ae (Eventually.of_forall fun v => by
    dsimp only
    rw [show x-(x-y-v)-y = v by ring,show x-y-v=x-v-y by ring,mul_comm])

theorem pieces (s : Shape ψ B) (c : Continuous φ) (x : ℝ) (S : Finset ℕ) (p w : ℕ → ℝ) :
    (∫ v in Set.Ioc (-B) B, ψ v * smooth S p w φ (x-v)) =
      ∑ i ∈ S, w i * ∫ v in Set.Ioc (-B) B, ψ v * φ (x-v-p i) := by
  simp only [smooth,mul_sum,← integral_const_mul]
  have e (i : ℕ) : Continuous (fun v => ψ v*(w i * φ (x-v-p i))) :=
    s.cont.mul (continuous_const.mul (c.comp ((continuous_const.sub continuous_id).sub continuous_const)))
  rw [integral_finsetSum S (fun i _ => (e i).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
  apply sum_congr rfl
  intro i _
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

theorem commute (s : Shape φ A) (t : Shape ψ B) (x : ℝ) (S : Finset ℕ) (p w : ℕ → ℝ) :
    (∫ v in Set.Ioc (-B) B, ψ v * smooth S p w φ (x-v)) =
      ∫ v in Set.Ioc (-A) A, φ v * smooth S p w ψ (x-v) := by
  rw [pieces t s.cont,pieces s t.cont]
  exact sum_congr rfl fun i _ => congrArg (w i * ·) (commute_one s t x (p i))

#print axioms Shape.away
#print axioms Shape.area
#print axioms smooth_cont
#print axioms commute_one
#print axioms pieces
#print axioms commute
end LocalLegendre.RunKaze
