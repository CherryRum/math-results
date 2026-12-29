import RunClovePowers
import RunCloveWeight

/-! One bandwidth for all the blocks between the lower cutoff and M. -/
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
def spot (H r : ℕ) := log r + log (r+H : ℕ)
def speed (M H : ℕ) := (M:ℝ)/H


theorem scale_ge (u : 0 < H) (w : H ≤ M) : 1 ≤ speed M H :=
  (one_le_div (by exact_mod_cast u : (0:ℝ)<H)).mpr (by exact_mod_cast w)

theorem log_step (i : 0 < r) (j : r ≤ s) (v : s ≤ M) :
    (s:ℝ)-r ≤ M*(log s-log r) := by
  have p : (0:ℝ) < r := by exact_mod_cast i
  have q : (0:ℝ) < s := by exact_mod_cast (i.trans_le j)
  have f := one_sub_inv_le_log_of_pos (div_pos q p)
  rw [inv_div,log_div q.ne' p.ne'] at f
  have k := mul_le_mul_of_nonneg_left f q.le
  rw [mul_sub,mul_one,mul_div_cancel₀ _ q.ne'] at k
  exact k.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v)
    (sub_nonneg.mpr (log_le_log p (Nat.cast_le.mpr j))))

theorem log_box (i : 0 < r) (v : r+H ≤ M) (u : 0 < H) {y : ℝ}
    (p : |speed M H*(y + -spot H r)| < 1) :
    2*log r < y ∧ y < 2*log (r+H : ℕ) := by
  have j := log_step i (Nat.le_add_right r H) v
  rw [Nat.cast_add,add_sub_cancel_left] at j
  have g : (0:ℝ) < H := by exact_mod_cast u
  have k : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  rw [speed,div_mul_eq_mul_div,abs_div,abs_of_pos g,div_lt_iff₀ g,one_mul,spot,
    Nat.cast_add] at p
  obtain ⟨l,h⟩ := abs_lt.mp p
  rw [Nat.cast_add]
  constructor <;> apply lt_of_mul_lt_mul_left _ k.le <;> linarith only [l,h,j]

theorem separation (i : 0 < r) (v : s+H ≤ M) (u : 0 < H) (g : r < s)
    (l : H ≤ 2*(s-r)) : 1 ≤ speed M H*(spot H s - spot H r) := by
  have p := log_step i g.le (by omega : s ≤ M)
  have q := log_step (show 0 < r+H by omega) (Nat.add_le_add_right g.le H) v
  have y : (H:ℝ) ≤ 2*((s:ℝ)-r) := by
    rw [← Nat.cast_sub g.le];exact_mod_cast l
  have k : (0:ℝ) < H := by exact_mod_cast u
  rw [speed,div_mul_eq_mul_div,le_div_iff₀ k,one_mul,spot,spot,Nat.cast_add,Nat.cast_add]
  rw [Nat.cast_add,Nat.cast_add] at q
  linarith only [p,q,y]

theorem distance (i : 0 < r) (v : s+H ≤ M) (g : r ≤ s)
    (p : 0 < G) (l : (M:ℝ) ≤ G*r) :
    exp |spot H s - spot H r| ≤ G^2 := by
  have a₁ : (0:ℝ) < r := by exact_mod_cast i
  have a₂ : (0:ℝ) < (r+H:ℕ) := by exact_mod_cast (by omega : 0 < r+H)
  have b₁ := log_le_log a₁ (Nat.cast_le.mpr g)
  have b₂ := log_le_log a₂ (Nat.cast_le.mpr (Nat.add_le_add_right g H))
  have b₃ := log_le_log (a₁.trans_le (Nat.cast_le.mpr g))
    ((Nat.cast_le.mpr (by omega : s ≤ M)).trans l)
  have b₄ := log_le_log (a₂.trans_le (Nat.cast_le.mpr (Nat.add_le_add_right g H)))
    ((Nat.cast_le.mpr v).trans (l.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right r H)) p.le)))
  rw [log_mul p.ne' a₁.ne'] at b₃
  rw [log_mul p.ne' a₂.ne'] at b₄
  rw [← exp_log (pow_pos p 2),exp_le_exp,log_pow,Nat.cast_ofNat,spot,spot,abs_le]
  constructor <;> linarith

#print axioms scale_ge
#print axioms log_step
#print axioms log_box
#print axioms separation
#print axioms distance
end LocalLegendre.RunClove
