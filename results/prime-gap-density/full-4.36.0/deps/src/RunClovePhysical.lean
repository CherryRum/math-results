import RunCloveStrip

/-! The real side of the explicit formula with a single common scaling. -/
noncomputable section
namespace LocalLegendre.RunClove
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


def testAt (m : ℝ → ℂ) (M H r : ℕ) := translate (dilate m (speed M H)) (-spot H r)

theorem edge (hm : Weight m B) (i : 0 < r) (v : r+H ≤ M) (u : 0 < H)
    {y : ℝ} (q : testAt m M H r y ≠ 0) :
    2*log r < y ∧ y < 2*log (r+H : ℕ) :=
  log_box i v u (lt_of_not_ge (fun j => q (hm.endpt _ j)))

theorem area (hm : Weight m B) (p : 0 < speed M H) :
    L1 (testAt m M H r) = 1 / speed M H := by
  rw [testAt,L1_shift,L1_scale _ p,hm.mass]

theorem lower (hm : Weight m B) (i : 0 < r) (v : r+H ≤ M) (u : 0 < H) :
    (r:ℝ) / speed M H ≤ (mainTerm (testAt m M H r)).re := by
  let k := testAt m M H r
  have p : 0 < speed M H := zero_lt_one.trans_le (scale_ge u (by omega))
  have h : Test k := (hm.test.scale p).shift _
  have l : Integrable (fun y : ℝ => k y * (exp (y/2) : ℂ)) :=
    (h.diff.continuous.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_id.div_const 2)))).integrable_of_hasCompactSupport
        h.supp.mul_right
  rw [← mul_one_div,← area (r:=r) hm p,L1,← integral_const_mul,mainTerm]
  refine le_trans ?_ (integral_re l).le
  refine integral_mono (h.integ.norm.const_mul (r:ℝ)) l.re (fun y => ?_)
  change (r:ℝ)*‖k y‖ ≤ (k y * (exp (y/2) : ℂ)).re
  by_cases g : k y = 0
  · simp [g]
  have f := (edge hm i v u g).1
  have e : (r:ℝ) ≤ exp (y/2) := (log_le_iff_le_exp (Nat.cast_pos.mpr i)).mp (by linarith)
  have a₁ : ‖k y‖ = (k y).re := hm.absolute _
  rw [a₁,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm (r:ℝ)]
  exact mul_le_mul_of_nonneg_left e (hm.nonneg _)

theorem atoms (hm : Weight m B) (i : 0 < r) (v : r+H ≤ M) (u : 0 < H) :
    (primeSum (testAt m M H r)).re ≤
      B*(∑ n ∈ Ioo (r^2) ((r+H)^2), wt n) := by
  rw [primeSum,tsum_eq_sum (s:=Ioo (r^2) ((r+H)^2))]
  · rw [Complex.re_sum,mul_sum]
    apply sum_le_sum
    intro n _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hm.bound _) (wt_nonneg n)
  intro n hn
  by_cases g : n = 0
  · simp [g]
  apply mul_eq_zero_of_right
  by_contra q
  obtain ⟨l,h⟩ := edge hm i v u q
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero g)
  have z : (0:ℝ) < r := by exact_mod_cast i
  have e : (0:ℝ) < (r+H:ℕ) := by exact_mod_cast (by omega : 0 < r+H)
  apply hn
  rw [mem_Ioo,← Nat.cast_lt (α:=ℝ),← Nat.cast_lt (α:=ℝ),Nat.cast_pow,Nat.cast_pow,
    ← log_lt_log_iff (pow_pos z 2) p,← log_lt_log_iff p (pow_pos e 2),log_pow,log_pow,Nat.cast_ofNat]
  exact ⟨l,h⟩

theorem detect (hm : Weight m B) (i : 0 < r) (v : r+H ≤ M) (u : 0 < H)
    (f : 1 ≤ 2*log r) :
    ((r:ℝ)-2) / speed M H - B*(∑ n ∈ Ioo (r^2) ((r+H)^2), wt n) ≤
      readout (dilate m (speed M H)) (spot H r) := by
  have p : 0 < speed M H := zero_lt_one.trans_le (scale_ge u (by omega))
  have h : Test (testAt m M H r) := (hm.test.scale p).shift _
  have y : Away (testAt m M H r) 1 :=
    fun j l => Classical.byContradiction fun e => (edge hm i v u e).1.not_ge (l.le.trans f)
  have w := (Complex.re_le_norm _).trans (coarse_tail h y)
  rw [area hm p] at w
  change _ ≤ (weilRHS (testAt m M H r)).re
  rw [formula h le_rfl y gammaControl gammaSeries,Complex.sub_re,Complex.sub_re]
  have k := lower hm i v u
  simp only [div_eq_mul_inv] at k w ⊢
  linarith only [w,k,atoms hm i v u]

#print axioms edge
#print axioms area
#print axioms lower
#print axioms atoms
#print axioms detect
end LocalLegendre.RunClove
