import RunImotojimaBase
noncomputable section
namespace LocalLegendre.RunImotojima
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

theorem even_product (a : fits M E) (c : capacity M E)
    (u : 0< s) (l : s≤2*M) (e : s%2=0) : s∈products (template M E) := by
  obtain ⟨k,r,d,h⟩ := Nat.exists_eq_two_pow_mul_odd (show s/2 ≠ 0 by omega)
  have p : 0< r := Nat.pos_of_ne_zero (by rintro rfl;rw [mul_zero] at h;omega)
  have t : r ≤ 2^k*r := Nat.le_mul_of_pos_left _ (by positivity)
  have g : s=2^(k+1)*r := by rw [pow_succ,mul_comm (2^k),mul_assoc,←h];omega
  obtain ⟨j,b,w⟩ := c
  rcases le_total (k+1) j with y|y
  · exact pair (small a (Nat.one_le_pow _ _ (by norm_num)) ((Nat.pow_le_pow_right (by norm_num) y).trans b))
      ((standard a).2.2 r p (by omega) (Nat.odd_iff.mp d)) g
  have v : 2^j∣s := g ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ y) _
  obtain ⟨z,hz⟩ := v
  have f : 1≤ z := Nat.pos_of_ne_zero (by rintro rfl;rw [mul_zero] at hz;omega)
  have q : z≤E := Nat.le_of_mul_le_mul_left (hz.symm.trans_le (l.trans w)) (by positivity)
  exact pair (small a (Nat.one_le_pow _ _ (by norm_num)) b) (small a f q) hz

theorem odd_product (a : fits M E) (u : 0< s) (l : s≤M+E)
    (e : s%2=1) (h : s∉band M E) : s∈products (template M E) := by
  have f := (standard a).2.2
  by_cases w : s≤M
  · exact pair (f s u w e) (f 1 le_rfl (by omega) rfl) (mul_one s).symm
  have g : ¬s.Prime := fun t => h (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,l⟩,t⟩)
  obtain ⟨b,y,_⟩ := a
  obtain ⟨x,z,v,r,q⟩ := (Nat.not_prime_iff_exists_mul_eq (show 2≤ s by omega)).mp g
  have i : 2≤ x := by
    by_contra! o
    have t := Nat.mul_le_mul_right z (show x≤1 by omega)
    omega
  have k : 2≤ z := by
    by_contra! o
    have t := Nat.mul_le_mul_left x (show z≤1 by omega)
    omega
  obtain ⟨t,j⟩ := Nat.odd_mul.mp (Nat.odd_iff.mpr (show x*z%2=1 by rw [q];exact e))
  have := Nat.mul_le_mul_right z i
  have := Nat.mul_le_mul_left x k
  exact pair (f x (by omega) (by omega) (Nat.odd_iff.mp t))
    (f z (by omega) (by omega) (Nat.odd_iff.mp j)) q.symm

#print axioms even_product
#print axioms odd_product
end LocalLegendre.RunImotojima
