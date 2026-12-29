import RunKazeSharp
noncomputable section
namespace LocalLegendre.RunKaze
open Finset Real Filter MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {N k j i n : ℕ} {a b r A B x y z u v h C D M : ℝ}
variable {φ ψ f g : ℝ → ℝ} {S : Finset ℕ} {p w : ℕ → ℝ}

variable {F : ℕ → ℝ → ℝ} {H Y G R : ℕ → ℝ}

theorem coarse (c : Continuous f) (m : 0 ≤ M) (d : Close f a b h r M)
    (p : 0 < h) (l : a ≤ b) (e : b-a ≤ 4*h) :
    |(∫ t in a..b, f t) - (b-a)*r| ≤ 4*(h*M) := by
  have z : |∫ t in a..b, f t-r| ≤ M*|b-a| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t u
    rw [Real.norm_eq_abs]
    apply d
    rw [Set.uIoc_of_le l] at u
    constructor <;> linarith [u.1,u.2]
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,abs_of_nonneg (sub_nonneg.mpr l)] at z
  linarith only [z,mul_le_mul_of_nonneg_left e m]

theorem accumulate (l : |G 0-z| ≤ 4*Y 0)
    (d : ∀ i < k, |G i-G (i+1)| ≤ Y i+4*Y (i+1)) :
    |G k-z| + Y k ≤ 5*∑ i ∈ range (k+1), Y i := by
  induction k with
  | zero =>
    simp only [sum_range_succ,range_zero,sum_empty,zero_add]
    linarith
  | succ k t =>
    have v := t (fun i y => d i (by omega))
    rw [sum_range_succ]
    have w := abs_sub_le (G (k+1)) (G k) z
    rw [abs_sub_comm (G (k+1)) (G k)] at w
    linarith only [w,v,d k (Nat.lt_succ_self k)]

theorem restrict (d : Close f a b A r M) (p : B ≤ A) : Close f a b B r M := by
  intro t e
  apply d
  constructor <;> linarith [e.1,e.2]

theorem monotone (s : ∀ i ≤ k, Shape (F i) (H i))
    (t : ∀ i < k, H i = 2*H (i+1)) (v : j ≤ k) : H j ≤ H 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j y =>
    have p := (s (j+1) v).pos
    linarith only [p,y (by omega),t j v]

theorem dyadic (s : ∀ i ≤ k, Shape (F i) (H i))
    (t : ∀ i < k, H i = 2*H (i+1)) (m : ∀ i ≤ k, 0 ≤ R i)
    (d : ∀ i ≤ k, Close (smooth S p w (F i)) a b (H 0) r (R i))
    (l : a ≤ b) (e : b-a ≤ 4*H 0) (g : clear S p a b (H k)) :
    |weight S p w a b - (b-a)*r| ≤ 5*∑ i ∈ range (k+1), H i*R i := by
  let G := fun i => ∫ z in a..b, smooth S p w (F i) z
  let Y := fun i => H i*R i
  have init : |G 0-(b-a)*r| ≤ 4*Y 0 :=
    coarse (smooth_cont (s 0 (by omega)).cont S p w) (m 0 (by omega))
      (d 0 (by omega)) (s 0 (by omega)).pos l e
  have step (i) (y : i < k) : |G i-G (i+1)| ≤ Y i+4*Y (i+1) := by
    have v := difference (s i y.le) (s (i+1) y) l (m i y.le) (m (i+1) y)
      (restrict (d i y.le) (monotone s t y)) (restrict (d (i+1) y) (monotone s t y.le))
    refine v.trans ?_
    unfold Y
    rw [t i y]
    exact le_of_eq (by ring)
  have b' := accumulate init step
  have u : 0 ≤ Y k := mul_nonneg (s k le_rfl).pos.le (m k le_rfl)
  rw [← recover (s k le_rfl) l g w]
  exact (le_add_of_nonneg_right u).trans b'

#print axioms coarse
#print axioms accumulate
#print axioms restrict
#print axioms monotone
#print axioms dyadic
end LocalLegendre.RunKaze
