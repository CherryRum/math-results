import Conjectures.Goldbach.LocalLegendreRunTandemOsc

/-! Evaluate a rectangular integral of a finite superposition of separated phases. -/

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

open Complex (I)

theorem separate {ι : Type*} (J : Finset ι) (f : ι → ℂ) (r s : ι → ℝ) (W T : ℝ) :
    (∫ t in -T..T, ∫ v in -W..W, ∑ i ∈ J, f i * osc (r i) t * osc (s i) v) =
      ∑ i ∈ J, f i * (∫ t in -T..T,osc (r i) t) * (∫ v in -W..W,osc (s i) v) := by
  have e (t : ℝ) :
      (∫ v in -W..W, ∑ i ∈ J, f i * osc (r i) t * osc (s i) v) =
        ∑ i ∈ J, f i * osc (r i) t * (∫ v in -W..W,osc (s i) v) := by
    rw [intervalIntegral.integral_finsetSum (by intros; apply Continuous.intervalIntegrable;unfold osc;fun_prop)]
    exact sum_congr rfl (fun i _ => intervalIntegral.integral_const_mul _ _)
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (by intros; apply Continuous.intervalIntegrable;unfold osc;fun_prop)]
  exact sum_congr rfl (fun i _ => by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul])

def tone (S : Finset ℕ) (f : ℕ → ℂ) (t : ℝ) := ∑ a ∈ S, f a * osc (-log a) t
def amp (f : ℕ → ℂ) (x : ℕ × ℕ) := f x.1 * conj (f x.2)
def gap (x : ℕ × ℕ) := log x.2 - log x.1

theorem tone_cont (S : Finset ℕ) (f : ℕ → ℂ) : Continuous (tone S f) :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul (osc_cont _))

theorem tone_sq (S : Finset ℕ) (f : ℕ → ℂ) (t : ℝ) :
    ((‖tone S f t‖^2:ℝ):ℂ) = ∑ x ∈ S ×ˢ S, amp f x * osc (gap x) t := by
  rw [Complex.ofReal_pow,←Complex.mul_conj',tone,map_sum,sum_mul_sum,←sum_product']
  apply sum_congr rfl
  intro x _
  simp only [osc,amp,gap,map_mul,←Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I]
  rw [mul_mul_mul_comm,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem shear (S : Finset ℕ) (f g : ℕ → ℂ) (t v : ℝ) :
    ((‖tone S f (t+v)‖^2*‖tone S g t‖^2:ℝ):ℂ) =
      ∑ z ∈ (S ×ˢ S) ×ˢ (S ×ˢ S), (amp f z.1 * amp g z.2) *
        osc (gap z.1+gap z.2) t * osc (gap z.1) v := by
  rw [Complex.ofReal_mul,tone_sq,tone_sq,sum_mul_sum,←sum_product']
  apply sum_congr rfl
  intro x _
  rw [mul_mul_mul_comm,mul_assoc (amp f x.1 * amp g x.2)]
  unfold osc
  rw [←Complex.exp_add,←Complex.exp_add]
  congr 2
  push_cast
  ring

#print axioms separate
#print axioms tone_cont
#print axioms tone_sq
#print axioms shear
end LocalLegendre.RunTandem
