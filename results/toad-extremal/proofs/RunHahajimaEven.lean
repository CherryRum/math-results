import RunHahajimaFamily
noncomputable section
namespace LocalLegendre.RunHahajima
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y s z : ℕ} {A : Finset ℕ}


theorem double (l : 4≤ n) (h : family n D A) (d : b∈A) (k : ℕ)
    (p : 1≤ a) (r : a≤ n) (t : 2*a*(2^k*b) ≤ 2*n^2) :
    2*a*(2^k*b) ∈ products A := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero,one_mul]
    exact pair (small l h (x:=2*a) (by omega) (by omega)) d rfl
  | succ k ih =>
    by_cases y : 2*a≤ n
    · have w : 2*a*(2^(k+1)*b)=2*(2*a)*(2^k*b) := by rw [pow_succ];ring
      rw [w] at t ⊢
      exact ih (by omega) y t
    have u := (inside h d).1.1
    have e : 1 ≤ 2^(k+1)*b := Nat.mul_pos (by positivity) u
    have g : 2^(k+1)*b ≤ 2*n := by
      by_contra! f
      nlinarith only [Nat.mul_le_mul (show n≤2*a by omega) (show 2*n+1≤2^(k+1)*b by omega),t,l]
    exact pair (small l h (x:=2*a) (by omega) (by omega)) (small l h e g) rfl

theorem even_case (l : 4≤ n) (h : family n D A) (p : 1≤D)
    (r : n^2≤D^3) (u : 0< s) (e : s≤2*n^2) (g : s%2=0) :
    s∈products A := by
  obtain ⟨k,m,y,w⟩ := Nat.exists_eq_two_pow_mul_odd (show s/2 ≠ 0 by omega)
  have a : 0< m := Nat.pos_of_ne_zero (by rintro rfl;rw [mul_zero] at w;omega)
  have b : m≤ n^2 := by
    have v : m ≤ 2^k*m := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  obtain ⟨x,z,o,i,t,j,_,v⟩ := ordered p a (b.trans r) (show m<(n+1)^2 by nlinarith)
  have q : z∈A := kept h j (by
    have f : z≤ x*z := Nat.le_mul_of_pos_left _ i
    omega) ((Nat.odd_mul.mp (o ▸ y : Odd (x*z))).2) v
  have c : s = 2*x*(2^k*z) := by
    calc
      _ = 2*(s/2) := by omega
      _ = _ := by rw [w,o];ring
  rw [c] at e ⊢
  exact double l h q k i t e

#print axioms double
#print axioms even_case
end LocalLegendre.RunHahajima
