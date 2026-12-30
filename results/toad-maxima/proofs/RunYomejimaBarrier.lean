import RunImotojimaResult
noncomputable section
namespace LocalLegendre.RunYomejima
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y s z : ℕ} {A : Finset ℕ}

open RunHahajima (inner outer roof valid family primes defect toad basic)

open RunHahajima (sums products)
open RunHahajima (sum_pair pair)
variable {E R Z : ℕ} {S W : Finset ℕ}

open RunImotojima (fits template band full capacity)

def base (E : ℕ) := 2^Nat.log 2 E

theorem bounds (a : 1≤E) : base E≤E ∧ E<2*base E := by
  refine ⟨Nat.pow_log_le_self _ (by omega),?_⟩
  have t := Nat.lt_pow_succ_log_self (show 1<2 by norm_num) E
  rwa [pow_succ',←base] at t

theorem split (a : 1≤E) (u : 1≤ y) (v : y≤E ∨ y%2=1) (r : 2*base E∣x*y) : x%2=0 := by
  by_contra e
  have c : Nat.Coprime (2*base E) x := by
    rw [base,←pow_succ']
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left _
  have h := c.dvd_of_dvd_mul_left r
  have z := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 2 (base E)).trans h)
  have f := (bounds a).2
  have g : 2*base E≤ y := Nat.le_of_dvd (by omega) h
  omega

theorem large (h : p.Prime) (g : E<2*p) (o : p≠2)
    (u : 1≤ x) (b : x≤E ∨ x%2=1) (e : x%2=0) : ¬p∣x := by
  intro v
  obtain ⟨t,d⟩ := v
  have w := Nat.odd_iff.mp (h.odd_of_ne_two o)
  have j : 2≤ t := by
    by_contra! a
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp at d <;> omega
  have := Nat.mul_le_mul_left p j
  rw [mul_comm p 2] at this
  omega

#print axioms bounds
#print axioms split
#print axioms large
end LocalLegendre.RunYomejima
