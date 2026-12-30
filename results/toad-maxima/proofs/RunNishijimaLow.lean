import RunIotoResult
noncomputable section
namespace LocalLegendre.RunNishijima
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

open RunYomejima (base)

variable {F G : Finset ℕ} {h w : ℕ}

open RunIoto (repr complete evens step one pad)

theorem push (a : fits M E) (u : r∈template M E)
    (t : 2^i≤ base E^k) : repr (template M E) (k+1) (2^i*r) := by
  have p := a.1
  have l := (RunYomejima.bounds (show 1≤E by omega)).1
  have q := RunImotojima.small a (x:=1) le_rfl (by omega)
  induction k generalizing i with
  | zero =>
    rw [pow_zero] at t
    have h : 2^i=1 := le_antisymm t (Nat.one_le_pow _ _ (by norm_num))
    rw [h,one_mul]
    exact one.mpr u
  | succ k ih =>
    by_cases z : 2^i≤ base E
    · have f := RunImotojima.small a (Nat.one_le_pow _ _ (by norm_num)) (z.trans l)
      exact step.mpr ⟨_,f,r,pad q (one.mpr u) (by omega),rfl⟩
    have w : Nat.log 2 E ≤ i := (Nat.pow_le_pow_iff_right (by norm_num : 1<2)).mp
      (le_of_not_ge z)
    have v : 2^i=base E*2^(i-Nat.log 2 E) := by
      rw [base,←pow_add,Nat.add_sub_of_le w]
    rw [v,pow_succ'] at t
    have h := ih (Nat.le_of_mul_le_mul_left t (by unfold base;positivity))
    have f := RunImotojima.small a (x:=base E) (Nat.one_le_pow _ _ (by norm_num)) l
    rw [v,mul_assoc]
    exact step.mpr ⟨_,f,_,h,rfl⟩

theorem low (a : fits M E) (p : 0< s) (u : s≤2*M) (e : s%2=0)
    (b : ¬2*base E^k∣s) : repr (template M E) (k+1) s := by
  obtain ⟨i,r,h,t⟩ := Nat.exists_eq_two_pow_mul_odd (show s/2≠0 by omega)
  have y : 1≤ r := Nat.pos_of_ne_zero (by rintro rfl;rw [mul_zero] at t;omega)
  have g : r ≤ 2^i*r := Nat.le_mul_of_pos_left _ (by positivity)
  have v : s=2^(i+1)*r := by rw [pow_succ',mul_assoc,←t];omega
  rw [v]
  apply push a ((RunImotojima.standard a).2.2 r y (by omega) (Nat.odd_iff.mp h))
  by_contra! z
  apply b
  rw [v]
  apply dvd_mul_of_dvd_left
  unfold base at z ⊢
  rw [←pow_mul] at z
  rw [←pow_mul,←pow_succ']
  exact pow_dvd_pow _ (by
    by_contra! f
    exact z.not_ge (Nat.pow_le_pow_right (by norm_num) (by omega)))

#print axioms push
#print axioms low
end LocalLegendre.RunNishijima
