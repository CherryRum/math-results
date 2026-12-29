import RunNoriPrimes

/-! Convert from the size parameter to the index of the last prime, retaining the coefficient. -/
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

def upper (a : ℝ) (N : ℕ) := a*N*log N

theorem log_upper (p : 0 < a) :
    Tendsto (fun N : ℕ => log (upper a N)/log N) atTop (𝓝 1) := by
  have y := tendsto_natCast_atTop_atTop (R:=ℝ)
  have v := tendsto_log_atTop.comp y
  have f := ((tendsto_const_nhds (x:=log a)).div_atTop v).add_const 1
  have r := f.add (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp v)
  rw [zero_add,add_zero] at r
  refine r.congr' ?_
  filter_upwards [y.eventually_gt_atTop 1] with N h
  have k := log_pos h
  have l := zero_lt_one.trans h
  change log a/log N + 1 + log (log N)/log N = _
  rw [upper,log_mul (by positivity) k.ne',log_mul p.ne' l.ne']
  field_simp

theorem count_limit (p : 0 < a) :
    Tendsto (fun N : ℕ => (Nat.primeCounting ⌊upper a N⌋₊:ℝ)/N) atTop (𝓝 a) := by
  have y := tendsto_natCast_atTop_atTop (R:=ℝ)
  have z : Tendsto (upper a) atTop atTop :=
    (y.const_mul_atTop p).atTop_mul_atTop₀ (tendsto_log_atTop.comp y)
  have pnt := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x h
    exact div_ne_zero (by linarith) (log_pos h).ne')).mp Nat.isEquivalent_primeCounting
  have m := (pnt.comp z).mul ((tendsto_const_nhds (x:=a)).div (log_upper p) one_ne_zero)
  rw [one_mul,div_one] at m
  refine m.congr' ?_
  filter_upwards [y.eventually_gt_atTop 1,z.eventually_gt_atTop 1] with N h u
  have k := log_pos h
  have i := log_pos u
  have l := zero_lt_one.trans h
  have f := zero_lt_one.trans u
  change (Nat.primeCounting ⌊upper a N⌋₊:ℝ)/(upper a N / log (upper a N)) *
    (a/(log (upper a N)/log N)) = _
  field_simp
  unfold upper
  ring

theorem nth_limit (v : 1 < a) :
    ∀ᶠ N : ℕ in atTop, (nthP N:ℝ) ≤ a*N*log N ∧ log (nthP N) ≤ a*log N := by
  have p := zero_lt_one.trans v
  filter_upwards [(count_limit p).eventually (lt_mem_nhds v),(log_upper p).eventually (gt_mem_nhds v),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop 1] with N c u m
  have l := zero_lt_one.trans m
  have w := (one_lt_div l).mp c
  have k : N < Nat.primeCounting ⌊upper a N⌋₊ := by exact_mod_cast w
  have h : nthP N ≤ ⌊upper a N⌋₊ := by
    by_contra! f
    have r := Nat.monotone_primeCounting' (show ⌊upper a N⌋₊+1 ≤ nthP N from f)
    rw [nthP,Nat.primeCounting'_nth_eq] at r
    exact k.not_ge r
  have j : (nthP N:ℝ) ≤ upper a N := (Nat.cast_le.mpr h).trans
    (Nat.floor_le (by unfold upper;have := log_pos m;positivity))
  have t : 0 < (nthP N:ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime N).pos
  exact ⟨j,(log_le_log t j).trans ((div_lt_iff₀ (log_pos m)).mp u).le⟩

#print axioms log_upper
#print axioms count_limit
#print axioms nth_limit
end LocalLegendre.RunNori
