import RunSoraBudget
noncomputable section
namespace LocalLegendre.RunHaru
open Finset Filter MeasureTheory PrimeGaps
open scoped Topology Classical ContDiff ComplexConjugate Real ArithmeticFunction
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {m : ℝ → ℂ} {T D E c h : ℝ} {S : Finset ℕ} {b x : ℕ → ℝ}
open PrimeGaps.PositiveSide
variable {k : ℝ → ℂ}
open Wings Real
variable {r n H M N : ℕ} {δ ε : ℝ}
variable {B : ℝ}
variable {G : ℝ} {s : ℕ}
open RunClove RunThyme RunTulsi
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}
variable (F : ℕ → ContDiffBump (0:ℝ))
variable {L w : ℕ → ℝ}
variable {len : ℕ → ℕ}
variable {C : ℝ}

variable {A α : ℝ} {i : ℕ}

theorem constant {x : ℝ} (g : |x| ≤ ψ.rIn) : ψ.normed volume x = 1/(∫ t, ψ t) := by
  rw [ψ.normed_def,ψ.one_of_mem_closedBall]
  simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using g

theorem plateau {x : ℝ} (g : |x|+φ.rOut ≤ ψ.rIn) :
    1/(2*ψ.rOut) ≤ (kernel φ ψ x).re := by
  have j : |x| ≤ ψ.rIn := by linarith only [φ.rOut_pos,g]
  have d : Fourier.smooth φ (ψ.normed volume) x = ψ.normed volume x := by
    apply φ.normed_convolution_eq_right
    intro y hy
    rw [Metric.mem_ball,Real.dist_eq] at hy
    rw [constant ψ j,constant ψ (by linarith only [hy,g,abs_sub_abs_le_abs_sub y x])]
  change _ ≤ Fourier.smooth φ (ψ.normed volume) x
  rw [d,constant ψ j]
  have v := ψ.integral_le_measure_closedBall volume
  rw [Real.volume_real_closedBall ψ.rOut_pos.le] at v
  exact one_div_le_one_div_of_le ψ.integral_pos v

theorem log_up (p : 0 < r) :
    log (r+1:ℕ)-log r ≤ 1/r := by
  have h : 0 < (r:ℝ) := by positivity
  rw [← log_div (by positivity) h.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

theorem prime_angle (p : 0 < r) (s : n ∈ primes r 1) :
    |log n + -spot 1 r| ≤ 1/r ∧ 2*log r/(r+1:ℕ) ≤ wt n := by
  obtain ⟨y,b⟩ := mem_filter.mp s
  obtain ⟨l,u⟩ := mem_Ioo.mp y
  have m : (0:ℝ)<n := by have := b.pos;positivity
  have h : (0:ℝ)<r := by positivity
  have v := log_le_log (by positivity) (show (r:ℝ)^2 ≤ (n:ℝ) by exact_mod_cast l.le)
  have x : (n:ℝ) ≤ ((r+1:ℕ):ℝ)^2 := by exact_mod_cast u.le
  have d := log_le_log m x
  rw [log_pow,Nat.cast_ofNat] at v d
  constructor
  · rw [abs_le,spot]
    constructor <;> linarith only [v,d,log_up p]
  rw [wt,ArithmeticFunction.vonMangoldt_apply_prime b]
  exact div_le_div₀ (log_natCast_nonneg _) v (by positivity)
    (Real.sqrt_le_iff.mpr ⟨by positivity,x⟩)

theorem credit (p : 0 < r) (s : n ∈ primes r 1)
    (f : 1/(r:ℝ)+φ.rOut ≤ ψ.rIn) :
    (2*log r/(r+1:ℕ))*(1/(2*ψ.rOut)) ≤ wt n*(target φ ψ r 1 (log n)).re := by
  obtain ⟨y,l⟩ := prime_angle p s
  have k := ψ.rOut_pos
  exact mul_le_mul l (plateau φ ψ ((add_le_add_left y _).trans f))
    (by positivity) (wt_nonneg _)

#print axioms constant
#print axioms plateau
#print axioms log_up
#print axioms prime_angle
#print axioms credit
end LocalLegendre.RunHaru
