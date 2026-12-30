import Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt

/-!
The interval formula at Andrica's exact cutoff, using an integer radius.
-/
namespace ToadExtremal
open Finset LocalLegendre
open RunHahajima (toad)
variable {M q r : ℕ}
set_option maxHeartbeats 1200000

/-- Rounded square root, written with integer arithmetic. -/
def radius (M : ℕ) := ((4*M-1).sqrt+1)/2

def andricaSize (M : ℕ) := (M+1)/2 + radius M

theorem radius_bounds (m : 5 ≤ M) :
    (2*radius M-1)^2 < 4*M ∧ 4*M ≤ (2*radius M+1)^2 := by
  have u := Nat.sqrt_le' (4*M-1)
  have v := Nat.lt_succ_sqrt' (4*M-1)
  rw [Nat.succ_eq_add_one] at v
  have z := Nat.pow_le_pow_left
    (show 2*radius M-1 ≤ (4*M-1).sqrt by unfold radius; omega) 2
  have w := Nat.pow_le_pow_left
    (show (4*M-1).sqrt+1 ≤ 2*radius M+1 by unfold radius; omega) 2
  omega

theorem radius_range (m : 5 ≤ M) (o : M%2=1)
    (l : (2*r-1)^2 < 4*M) (u : 4*M ≤ (2*r+1)^2) :
    enough M ((M+1)/2+r) := by
  have s : 0 < r := by
    by_contra! b
    rw [show r=0 by omega] at u
    norm_num at u
    omega
  have b : 2*r ≤ M := by
    by_contra! v
    have z := Nat.pow_le_pow_left (show M ≤ 2*r-1 by omega) 2
    nlinarith
  apply enough_of_square (by omega) (by omega)
  rw [show width M ((M+1)/2+r) = 2*r by unfold width; omega]
  exact u

theorem root_cutoff (m : 5 ≤ M) (o : M%2=1)
    (l : (2*r-1)^2 < 4*M) (u : 4*M ≤ (2*r+1)^2)
    (p : q.Prime) (b : M < q) :
    q < 2*((M+1)/2+r) ↔ Real.sqrt q - Real.sqrt M < 1 := by
  have s : 0 < r := by
    by_contra! g
    rw [show r=0 by omega] at u
    norm_num at u
    omega
  have v := Nat.odd_iff.mp (p.odd_of_ne_two (by omega))
  have lx : (2*(r:ℝ)-1)^2 < 4*(M:ℝ) := by
    have w : ((↑(2*r-1):ℝ))^2 < 4*(M:ℝ) := by exact_mod_cast l
    push_cast [Nat.cast_sub (show 1 ≤ 2*r by omega)] at w
    exact w
  have ux : 4*(M:ℝ) ≤ (2*(r:ℝ)+1)^2 := by exact_mod_cast u
  have j := Real.sq_sqrt (Nat.cast_nonneg M : (0:ℝ) ≤ M)
  have k := Real.sq_sqrt (Nat.cast_nonneg q : (0:ℝ) ≤ q)
  have h := Real.sqrt_nonneg (M:ℝ)
  have a := Real.sqrt_nonneg (q:ℝ)
  have rs : (1:ℝ) ≤ r := by exact_mod_cast s
  have lo : 2*(r:ℝ)-1 < 2*Real.sqrt M := by
    by_contra! g
    nlinarith [mul_self_le_mul_self (show 0 ≤ 2*Real.sqrt M by positivity) g]
  have hi : 2*Real.sqrt M ≤ 2*(r:ℝ)+1 := by
    by_contra! g
    nlinarith [mul_self_lt_mul_self (show 0 ≤ 2*(r:ℝ)+1 by positivity) g]
  constructor
  · intro y
    have z : (q:ℝ) ≤ M + 2*(r:ℝ) := by exact_mod_cast (show q ≤ M+2*r by omega)
    by_contra! f
    have g : Real.sqrt M + 1 ≤ Real.sqrt q := by linarith
    nlinarith [mul_self_le_mul_self (show 0 ≤ Real.sqrt M+1 by positivity) g]
  intro y
  by_contra! t
  have z : (M:ℝ)+2*(r:ℝ)+2 ≤ q := by exact_mod_cast (show M+2*r+2 ≤ q by omega)
  have g : Real.sqrt q < Real.sqrt M + 1 := by linarith
  nlinarith [mul_self_lt_mul_self a g]

theorem andrica_iff (m : 5 ≤ M) (o : M%2=1) :
    (∃ q : ℕ, q.Prime ∧ M < q ∧ Real.sqrt q - Real.sqrt M < 1) ↔
      ∀ A : Finset ℕ, A ⊆ Icc 1 M → toad A → A.card < andricaSize M := by
  obtain ⟨l,u⟩ := radius_bounds m
  rw [andricaSize,←prime_iff (radius_range m o l u)]
  constructor
  · rintro ⟨q,p,b,v⟩
    exact ⟨q,p,b,(root_cutoff m o l u p b).mpr v⟩
  rintro ⟨q,p,b,v⟩
  exact ⟨q,p,b,(root_cutoff m o l u p b).mp v⟩

/-- The usual consecutive-prime formulation. -/
theorem adjacent_iff (m : 5 ≤ M) (p : M.Prime) (b : M < q) (c : q.Prime)
    (next : ∀ z : ℕ, z.Prime → M < z → q ≤ z) :
    Real.sqrt q - Real.sqrt M < 1 ↔
      ∀ A : Finset ℕ, A ⊆ Icc 1 M → toad A → A.card < andricaSize M := by
  rw [←andrica_iff m (Nat.odd_iff.mp (p.odd_of_ne_two (by omega)))]
  constructor
  · exact fun h => ⟨q,c,b,h⟩
  rintro ⟨z,u,v,h⟩
  have r : Real.sqrt q ≤ Real.sqrt z := Real.sqrt_le_sqrt (by exact_mod_cast next z u v)
  linarith

#print axioms radius_bounds
#print axioms radius_range
#print axioms root_cutoff
#print axioms andrica_iff
#print axioms adjacent_iff
end ToadExtremal
