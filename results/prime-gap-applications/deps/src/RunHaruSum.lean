import RunHaruCover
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

theorem amount (p : 4 ≤ r) (w : φ.rOut+ψ.rOut ≤ 2/(r:ℝ))
    (f : 1/(r:ℝ)+φ.rOut ≤ ψ.rIn) :
    (primes r 1).card*((2*log r/(r+1:ℕ))*(1/(2*ψ.rOut))) ≤
      (primeSum (target φ ψ r 1)).re := by
  rw [primeSum,tsum_eq_sum (s:=range ((r+2)^2))]
  · rw [Complex.re_sum]
    have y := sum_le_sum (s:=primes r 1) fun n s => credit φ ψ (by omega : 0 < r) s f
    rw [sum_const,nsmul_eq_mul] at y
    have b : primes r 1 ⊆ range ((r+2)^2) := by
      intro n s
      exact mem_range.mpr ((mem_Ioo.mp (mem_filter.mp s).1).2.trans_le
        (Nat.pow_le_pow_left (by omega) _))
    refine (y.trans (sum_le_sum_of_subset_of_nonneg b
      (fun n _ _ => mul_nonneg (wt_nonneg _) (kernel_nonneg φ ψ _)))).trans ?_
    exact le_of_eq (sum_congr rfl fun _ _ => by
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];rfl)
  intro n hn
  by_cases g : n = 0
  · simp [g]
  apply mul_eq_zero_of_right
  by_contra u
  have k := (support φ ψ p w u).2
  have y : log n < log (((r+2:ℕ):ℝ)^2) := by rwa [log_pow,Nat.cast_ofNat]
  have h := (log_lt_log_iff (by positivity) (by positivity)).mp y
  exact hn (mem_range.mpr (by exact_mod_cast h))

theorem detect (p : 4 ≤ r) (w : φ.rOut+ψ.rOut ≤ 2/(r:ℝ))
    (f : 1/(r:ℝ)+φ.rOut ≤ ψ.rIn) :
    (primes r 1).card*((2*log r/(r+1:ℕ))*(1/(2*ψ.rOut))) - r - 4 ≤
      -readout (kernel φ ψ) (spot 1 r) := by
  have h : Test (target φ ψ r 1) := (smooth_test φ ψ).shift _
  have y : Away (target φ ψ r 1) 1 :=
    fun a l => Classical.byContradiction fun e => (support φ ψ p w e).1.not_ge l.le
  have m := neg_le_abs (tail (target φ ψ r 1)).re
  have u := (Complex.abs_re_le_norm _).trans (coarse_tail h y)
  rw [RunTulsi.area] at u
  have s := upper φ ψ p w
  rw [Nat.cast_add,Nat.cast_ofNat] at s
  change _ ≤ -(weilRHS (target φ ψ r 1)).re
  rw [formula h le_rfl y gammaControl gammaSeries,Complex.sub_re,Complex.sub_re]
  linarith only [m,u,s,amount φ ψ p w f]

#print axioms amount
#print axioms detect
end LocalLegendre.RunHaru
