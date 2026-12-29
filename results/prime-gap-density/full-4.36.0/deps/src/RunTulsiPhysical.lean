import RunTulsiKernel

/-! Both radii can depend on the square interval. The physical convolution does not cross its boundary. -/
noncomputable section
namespace LocalLegendre.RunTulsi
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
open RunClove RunThyme
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}

def target (r H : ℕ) := translate (kernel φ ψ) (-spot H r)

theorem edge (i : 0 < r) (u : 0 < H)
    (f : φ.rOut+ψ.rOut ≤ (H:ℝ)/(r+H:ℕ)) {y : ℝ} (q : target φ ψ r H y ≠ 0) :
    2*log r < y ∧ y < 2*log (r+H : ℕ) := by
  have p : |y + -spot H r| < (H:ℝ)/(r+H:ℕ) :=
    (lt_of_not_ge fun j => q (endpt φ ψ j)).trans_le f
  have l : 0 < (H:ℝ) := by exact_mod_cast u
  have z : 0 < ((r+H:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < r+H)
  apply log_box i le_rfl u
  rw [abs_mul,speed,abs_of_pos (div_pos z l)]
  convert mul_lt_mul_of_pos_left p (div_pos z l) using 1
  field_simp

theorem area (r H : ℕ) : L1 (target φ ψ r H) = 1 := by
  rw [target,L1_shift,mass]

theorem lower (i : 0 < r) (u : 0 < H) (f : φ.rOut+ψ.rOut ≤ (H:ℝ)/(r+H:ℕ)) :
    (r:ℝ) ≤ (mainTerm (target φ ψ r H)).re := by
  let k := target φ ψ r H
  have h : Test k := (smooth_test φ ψ).shift _
  have l : Integrable (fun y : ℝ => k y * (exp (y/2) : ℂ)) :=
    (h.diff.continuous.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_id.div_const 2)))).integrable_of_hasCompactSupport
        h.supp.mul_right
  rw [← mul_one (r:ℝ),← area φ ψ r H,L1,← integral_const_mul,mainTerm]
  refine le_trans ?_ (integral_re l).le
  refine integral_mono (h.integ.norm.const_mul (r:ℝ)) l.re (fun y => ?_)
  change (r:ℝ)*‖k y‖ ≤ (k y * (exp (y/2) : ℂ)).re
  by_cases g : k y = 0
  · simp [g]
  have f := (edge φ ψ i u f g).1
  have e : (r:ℝ) ≤ exp (y/2) := (log_le_iff_le_exp (Nat.cast_pos.mpr i)).mp (by linarith)
  have a₁ : ‖k y‖ = (k y).re := kernel_norm φ ψ _
  rw [a₁,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm (r:ℝ)]
  exact mul_le_mul_of_nonneg_left e (kernel_nonneg φ ψ _)

theorem atoms (i : 0 < r) (u : 0 < H) (f : φ.rOut+ψ.rOut ≤ (H:ℝ)/(r+H:ℕ)) :
    (primeSum (target φ ψ r H)).re ≤
      1/(2*ψ.rIn)*(∑ n ∈ Ioo (r^2) ((r+H)^2), wt n) := by
  rw [primeSum,tsum_eq_sum (s:=Ioo (r^2) ((r+H)^2))]
  · rw [Complex.re_sum,mul_sum]
    apply sum_le_sum
    intro n _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm (1/(2*ψ.rIn))]
    exact mul_le_mul_of_nonneg_left (bounded φ ψ _) (wt_nonneg n)
  intro n hn
  by_cases g : n = 0
  · simp [g]
  apply mul_eq_zero_of_right
  by_contra q
  obtain ⟨l,h⟩ := edge φ ψ i u f q
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero g)
  have z : (0:ℝ) < r := by exact_mod_cast i
  have e : (0:ℝ) < (r+H:ℕ) := by exact_mod_cast (by omega : 0 < r+H)
  apply hn
  rw [mem_Ioo,← Nat.cast_lt (α:=ℝ),← Nat.cast_lt (α:=ℝ),Nat.cast_pow,Nat.cast_pow,
    ← log_lt_log_iff (pow_pos z 2) p,← log_lt_log_iff p (pow_pos e 2),log_pow,log_pow,Nat.cast_ofNat]
  exact ⟨l,h⟩

theorem detect (i : 0 < r) (u : 0 < H) (f : φ.rOut+ψ.rOut ≤ (H:ℝ)/(r+H:ℕ))
    (j : 1 ≤ 2*log r) :
    (r:ℝ)-2 - 1/(2*ψ.rIn)*(∑ n ∈ Ioo (r^2) ((r+H)^2), wt n) ≤
      readout (kernel φ ψ) (spot H r) := by
  have h : Test (target φ ψ r H) := (smooth_test φ ψ).shift _
  have y : Away (target φ ψ r H) 1 :=
    fun a l => Classical.byContradiction fun e => (edge φ ψ i u f e).1.not_ge (l.le.trans j)
  have w := (Complex.re_le_norm _).trans (coarse_tail h y)
  rw [area] at w
  change _ ≤ (weilRHS (target φ ψ r H)).re
  rw [formula h le_rfl y gammaControl gammaSeries,Complex.sub_re,Complex.sub_re]
  linarith only [w,lower φ ψ i u f,atoms φ ψ i u f]

#print axioms edge
#print axioms area
#print axioms lower
#print axioms atoms
#print axioms detect
end LocalLegendre.RunTulsi
