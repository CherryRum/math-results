import RunNoriIntervals

/-! Measure the whole contribution of prime powers in each arbitrary open interval. -/
noncomputable section
namespace LocalLegendre.RunNori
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
variable (F : ℕ → ContDiffBump (0:ℝ))
variable {L w : ℕ → ℝ}
variable {len : ℕ → ℕ}
variable {C : ℝ}
open RunTulsi
variable {P Q X i j : ℕ} {q : ℕ → ℕ} {A R Y : ℝ}

def located (P Q : ℕ) := translate (kernel φ ψ) (-mid P Q)

theorem allowed (i : 0 < P) (u : P < Q) (f : φ.rOut+ψ.rOut ≤ rad P Q)
    {y : ℝ} (v : located φ ψ P Q y ≠ 0) : log P < y ∧ y < log Q := by
  have p : |y + -mid P Q| < rad P Q :=
    (lt_of_not_ge fun j => v (endpt φ ψ j)).trans_le f
  obtain ⟨l,r⟩ := abs_lt.mp p
  obtain ⟨_,_,a,b⟩ := near i u
  constructor <;> linarith only [a,b,l,r]

theorem area (P Q : ℕ) : L1 (located φ ψ P Q) = 1 := by
  rw [located,L1_shift,RunTulsi.mass]

theorem lower (i : 0 < P) (u : P < Q) (f : φ.rOut+ψ.rOut ≤ rad P Q) :
    (√P) ≤ (mainTerm (located φ ψ P Q)).re := by
  let k := located φ ψ P Q
  have h : Test k := (smooth_test φ ψ).shift _
  have l : Integrable (fun y : ℝ => k y * (exp (y/2) : ℂ)) :=
    (h.diff.continuous.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_id.div_const 2)))).integrable_of_hasCompactSupport
        h.supp.mul_right
  rw [← mul_one (√P),← area φ ψ P Q,L1,← integral_const_mul,mainTerm]
  refine le_trans ?_ (integral_re l).le
  refine integral_mono (h.integ.norm.const_mul (√P)) l.re (fun y => ?_)
  change (√P)*‖k y‖ ≤ (k y * (exp (y/2) : ℂ)).re
  by_cases g : k y = 0
  · simp [g]
  have f := (allowed φ ψ i u f g).1
  have e : (√P) ≤ exp (y/2) := (log_le_iff_le_exp (sqrt_pos.mpr (Nat.cast_pos.mpr i))).mp (by rw [log_sqrt (Nat.cast_nonneg _)];linarith)
  have a₁ : ‖k y‖ = (k y).re := kernel_norm φ ψ _
  rw [a₁,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm (√P)]
  exact mul_le_mul_of_nonneg_left e (kernel_nonneg φ ψ _)

theorem atoms (i : 0 < P) (u : P < Q) (f : φ.rOut+ψ.rOut ≤ rad P Q) :
    (primeSum (located φ ψ P Q)).re ≤
      1/(2*ψ.rIn)*(∑ n ∈ Ioo P Q, wt n) := by
  rw [primeSum,tsum_eq_sum (s:=Ioo P Q)]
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
  obtain ⟨l,h⟩ := allowed φ ψ i u f q
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero g)
  have z : (0:ℝ) < P := by exact_mod_cast i
  have e : (0:ℝ) < Q := by exact_mod_cast i.trans u
  apply hn
  rw [mem_Ioo,← Nat.cast_lt (α:=ℝ),← Nat.cast_lt (α:=ℝ),
    ← log_lt_log_iff z p,← log_lt_log_iff p e]
  exact ⟨l,h⟩

theorem detect (i : 0 < P) (u : P < Q) (f : φ.rOut+ψ.rOut ≤ rad P Q)
    (j : 1 ≤ log P) :
    (√P)-2 - 1/(2*ψ.rIn)*(∑ n ∈ Ioo P Q, wt n) ≤
      readout (kernel φ ψ) (mid P Q) := by
  have h : Test (located φ ψ P Q) := (smooth_test φ ψ).shift _
  have y : Away (located φ ψ P Q) 1 :=
    fun a l => Classical.byContradiction fun e => (allowed φ ψ i u f e).1.not_ge (l.le.trans j)
  have w := (Complex.re_le_norm _).trans (coarse_tail h y)
  rw [area] at w
  change _ ≤ (weilRHS (located φ ψ P Q)).re
  rw [formula h le_rfl y gammaControl gammaSeries,Complex.sub_re,Complex.sub_re]
  linarith only [w,lower φ ψ i u f,atoms φ ψ i u f]

#print axioms allowed
#print axioms area
#print axioms lower
#print axioms atoms
#print axioms detect
end LocalLegendre.RunNori
