import SlopeFree

open Real
namespace ConjectureLab.Brocard.Spill
noncomputable section

/-- The mesh condition only. The independent check on measured mass still applies. -/
theorem spacingTest {d R h η : ℝ} (n : ℕ) (hn : 0 < n)
    (span : (n:ℝ)*h = R-d) :
    3.141593*n*h^2*η < safeBudget d η ↔
    3.141593*(R-d)^2*η < (n:ℝ)*safeBudget d η := by
  rw [← span]
  conv_lhs => rw [← mul_lt_mul_iff_right₀ (show (0:ℝ) < n by exact_mod_cast hn)]
  ring_nf

/-- With a unit span on each side, this particular rational mesh test at
    tolerance 1/160 switches between 19068 and 19069 cells per side. -/
theorem quarterSpacing (n : ℕ) (hn : 0 < n) :
    3.141593*(n:ℝ)*(1/(n:ℝ))^2*(1/160) < safeBudget (1/4) (1/160) ↔
    19069 ≤ n := by
  have h : (n:ℝ)*(1/(n:ℝ)) = (5:ℝ)/4-1/4 := by
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
    ring
  rw [spacingTest n hn h]
  have h1 : 3.141593*((5:ℝ)/4-1/4)^2*(1/160) ≥
      19068*safeBudget (1/4) (1/160) := by norm_num [safeBudget,safeSine,min_def,max_def]
  have h2 : 3.141593*((5:ℝ)/4-1/4)^2*(1/160) <
      19069*safeBudget (1/4) (1/160) := by norm_num [safeBudget,safeSine,min_def,max_def]
  have hb : 0 ≤ safeBudget (1/4) (1/160) := by norm_num [safeBudget,safeSine,min_def,max_def]
  constructor
  · intro valid
    by_contra! lt
    have low : (n:ℝ) ≤ 19068 := by exact_mod_cast (show n ≤ 19068 by omega)
    exact (not_lt.mpr ((mul_le_mul_of_nonneg_right low hb).trans h1)) valid
  · intro hi
    exact h2.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hb)

#print axioms spacingTest
#print axioms quarterSpacing
end
end ConjectureLab.Brocard.Spill
