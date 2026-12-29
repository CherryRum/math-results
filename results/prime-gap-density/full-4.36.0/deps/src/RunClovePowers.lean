import PrimeGaps07998.BoxCount
import PrimeGaps07998.RightWeil

/-! Count the contribution of higher powers separately, including squares at the boundaries. -/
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

def light (a b : ℕ) (δ : ℝ) :=
  ∀ P : Finset ℕ, (∀ n ∈ P, a < n ∧ n ≤ b ∧ ¬ n.Prime) → ∑ n ∈ P, wt n ≤ δ

theorem join_light {a b c : ℕ} (u : light a b δ) (v : light b c ε) :
    light a c (δ+ε) := by
  intro P p
  rw [← sum_filter_add_sum_filter_not P (fun n => n ≤ b)]
  apply add_le_add
  · apply u
    intro n i
    obtain ⟨j,k⟩ := mem_filter.mp i
    exact ⟨(p n j).1,k,(p n j).2.2⟩
  apply v
  intro n i
  obtain ⟨j,k⟩ := mem_filter.mp i
  exact ⟨lt_of_not_ge k,(p n j).2⟩

theorem one_light (p : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, light (r^2) ((r+1)^2) δ := by
  obtain ⟨B,g⟩ := eventually_atTop.mp (high_small (show 0 < δ/3 by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B,
    eventually_ge_atTop 1] with r i j
  have q : ∀ a b : ℕ, r^2 ≤ a → b ≤ a+r → light a b (δ/3) := by
    intro a b y z P w
    have e : r ≤ a := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans y
    have t : (r:ℝ)^2 ≤ a := by exact_mod_cast y
    have l : (r:ℝ) ≤ √a := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr t
    apply g a (i.trans (Nat.cast_le.mpr e)) P _ (fun n v => (w n v).2.2)
    intro n v
    exact ⟨Nat.cast_lt.mpr (w n v).1,
      (show (n:ℝ) ≤ a+r by exact_mod_cast (w n v).2.1.trans z).trans (by linarith)⟩
  rw [show δ = δ/3+δ/3+δ/3 by ring]
  exact join_light (join_light
    (q _ (r^2+r) le_rfl le_rfl) (q _ (r^2+r+r) (by omega) le_rfl))
      (q _ _ (by omega) (by nlinarith))

theorem powers (p : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ H : ℕ, light (r^2) ((r+H)^2) (H*δ) := by
  obtain ⟨N,h⟩ := eventually_atTop.mp (one_light p)
  filter_upwards [eventually_ge_atTop N] with r i H
  induction H with
  | zero =>
    simp only [Nat.add_zero,Nat.cast_zero,zero_mul]
    intro P g
    have f : P = ∅ := eq_empty_iff_forall_notMem.mpr fun n m =>
      (g n m).1.not_ge (g n m).2.1
    simp [f]
  | succ H ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact join_light ih (h _ (by omega : N ≤ r+H))

def primes (r H : ℕ) := (Ioo (r^2) ((r+H)^2)).filter Nat.Prime

theorem cost (l : light (r^2) ((r+H)^2) (H*δ)) (i : 0 < r) (j : r+H ≤ M) :
    ∑ n ∈ Ioo (r^2) ((r+H)^2), wt n ≤ (primes r H).card * (2*log M/r)+H*δ := by
  rw [← sum_filter_add_sum_filter_not (Ioo _ _) Nat.Prime]
  apply add_le_add
  · rw [← nsmul_eq_mul,primes,← sum_const]
    apply sum_le_sum
    intro n h
    have g := mem_Ioo.mp (mem_filter.mp h).1
    have e : (n:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast g.2.le.trans (Nat.pow_le_pow_left j 2)
    have w : (r:ℝ) ≤ √n := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
      (by exact_mod_cast g.1.le)
    have t : 0 < (r:ℝ) := by exact_mod_cast i
    have f := log_le_log (Nat.cast_pos.mpr (mem_filter.mp h).2.pos) e
    rw [log_pow,Nat.cast_ofNat] at f
    exact div_le_div₀ (mul_nonneg (by norm_num) (log_natCast_nonneg _))
      (ArithmeticFunction.vonMangoldt_le_log.trans f) t w
  apply l
  intro n h
  have g := mem_Ioo.mp (mem_filter.mp h).1
  exact ⟨g.1,g.2.le,(mem_filter.mp h).2⟩

#print axioms join_light
#print axioms one_light
#print axioms powers
#print axioms cost
end LocalLegendre.RunClove
