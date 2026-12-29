import RunNoriIndex

/-! The Cramér upper bound in index form with an explicit leading coefficient. -/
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
variable {α ξ : ℝ} {J : ℕ}
variable {η Z : ℝ}
variable {Y₀ : ℕ} {t : ℝ}
variable {a : ℝ}

theorem indexed (hr : RealWeil) (r : 7/12 < B) :
    ∀ᶠ N : ℕ in atTop, (squares N:ℝ) < B*N*(log N)^4 := by
  let A := (7/12+B)/2
  have w : 7/12 < A := by unfold A;linarith
  have k : 0 < A := by linarith
  have v : Continuous (fun t : ℝ => A*t^4) := by fun_prop
  have f := (v.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (1:ℝ)))
  have y : A*1^4 < B := by unfold A;linarith
  obtain ⟨d,g,z⟩ := (eventually_mem_nhdsWithin.and (f.eventually (gt_mem_nhds y))).exists
  have e : 1 < d := g
  have t := zero_lt_one.trans e
  filter_upwards [prime_bound hr w,nth_limit e] with N h i
  have l := log_natCast_nonneg N
  have a : 0 ≤ (nthP N:ℝ) := Nat.cast_nonneg _
  refine h.trans_le ?_
  calc
    _ ≤ A*(d*N*log N)*(d*log N)^3 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left i.1 k.le)
        (pow_le_pow_left₀ (log_natCast_nonneg _) i.2 3)
        (pow_nonneg (log_natCast_nonneg _) _) (by positivity)
    _ = A*d^4*N*(log N)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_lt z)
      (Nat.cast_nonneg _)) (by positivity)

open Asymptotics in
theorem cramer (hr : RealWeil) :
    (fun N : ℕ => ((∑ i ∈ range N, gap i ^ 2) : ℝ)) =O[atTop]
      (fun N : ℕ => (N:ℝ) * (log N)^4) := by
  apply IsBigO.of_bound 1
  filter_upwards [indexed hr (by norm_num : (7:ℝ)/12 < 1)] with N e
  have w : ‖(squares N:ℝ)‖ ≤ 1*‖(N:ℝ)*(log N)^4‖ := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (squares N:ℝ)),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ N*(log N)^4),one_mul]
    simpa only [one_mul] using e.le
  simpa only [squares,Nat.cast_sum,Nat.cast_pow] using w

#print axioms indexed
#print axioms cramer
end LocalLegendre.RunNori
