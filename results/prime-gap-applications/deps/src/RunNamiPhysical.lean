import RunNamiZone
noncomputable section
namespace LocalLegendre.RunNami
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

variable {u v z : ℝ} {q j : ℕ}

theorem poles (p : 8 ≤ N) (l : N ≤ r) (j : r < 2*N)
    (a : φ.rOut+φ.rOut ≤ pad N) (b : localAt N r u) :
    |(mainTerm (sample φ u)).re - r| ≤ 4 := by
  let k := sample φ u
  have h : Test k := (smooth_test φ φ).shift _
  have i : Integrable (fun y : ℝ => k y * (exp (y/2) : ℂ)) :=
    (h.diff.continuous.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_id.div_const 2)))).integrable_of_hasCompactSupport
        h.supp.mul_right
  have y : L1 k = 1 := by unfold k sample;rw [L1_shift,RunTulsi.mass]
  have d : |(mainTerm k).re - r| ≤ 4 := by
    have v : (∫ z, (r:ℝ)*‖k z‖) = r := by rw [integral_const_mul,← L1,y,mul_one]
    have z : (∫ t, (4:ℝ)*‖k t‖) = 4 := by rw [integral_const_mul,← L1,y,mul_one]
    change |RCLike.re (mainTerm k) - (r:ℝ)| ≤ 4
    unfold mainTerm
    rw [← integral_re i,← v,← integral_sub i.re (h.integ.norm.const_mul (r:ℝ))]
    refine abs_integral_le_integral_abs.trans ?_
    refine le_trans ?_ z.le
    apply integral_mono (i.re.sub (h.integ.norm.const_mul (r:ℝ))).abs (h.integ.norm.const_mul 4)
    intro t
    change |(k t * (exp (t/2) : ℂ)).re - r*‖k t‖| ≤ 4*‖k t‖
    by_cases g : k t = 0
    · simp [g]
    obtain ⟨_,f,w⟩ := bounds φ p l j a b g
    have e : exp (t/2) ≤ (r+4:ℕ) := (le_log_iff_exp_le (by positivity)).mp (by linarith)
    have m : ((r-3:ℕ):ℝ) ≤ exp (t/2) :=
      (log_le_iff_le_exp (Nat.cast_pos.mpr (by omega))).mp (by linarith)
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat] at m
    rw [Nat.cast_add,Nat.cast_ofNat] at e
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      show (k t).re = ‖k t‖ from (kernel_norm φ φ _).symm,mul_comm ‖k t‖,
      ← sub_mul,abs_mul,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) (norm_nonneg _)
  exact d

theorem arithmetic (p : 8 ≤ N) (l : N ≤ r) (j : r < 2*N)
    (a : φ.rOut+φ.rOut ≤ pad N) (b : localAt N r u) :
    (primeSum (sample φ u)).re = RunKaze.smooth (atoms N) angle wt (shape φ) u := by
  rw [primeSum,tsum_eq_sum (s:=atoms N)]
  · rw [Complex.re_sum]
    apply sum_congr rfl
    intro n _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    unfold shape angle sample translate
    rw [show -(u-log n) = log n + -u by ring]
    rfl
  intro n hn
  by_cases g : n = 0
  · simp [g]
  apply mul_eq_zero_of_right
  by_contra v
  have k := (bounds φ p l j a b v).2.2
  have y : log n < log (((r+4:ℕ):ℝ)^2) := by rwa [log_pow,Nat.cast_ofNat]
  have h := (log_lt_log_iff (by positivity) (by positivity)).mp y
  exact hn (mem_range.mpr ((by exact_mod_cast h : n < (r+4)^2).trans_le
    (Nat.pow_le_pow_left (by omega) 2)))

#print axioms poles
#print axioms arithmetic
end LocalLegendre.RunNami
