import RunNishijimaLow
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

def table (M E k : ℕ) :=
  ∀r : ℕ,E<2*r → base E^k*r≤M → repr (evens E) (k+1) (2*base E^k*r)

theorem repeat_base (a : fits M E) (g : x∈template M E) (k : ℕ) :
    repr (template M E) (k+1) (base E^k*x) := by
  induction k with
  | zero => rw [pow_zero,one_mul];exact one.mpr g
  | succ k ih =>
    have b := RunYomejima.bounds (le_trans (by norm_num) a.1)
    have l : 1≤ base E := by omega
    rw [pow_succ',mul_assoc]
    exact step.mpr ⟨_,RunImotojima.small a l b.1,_,ih,rfl⟩

theorem force (f : full M E A) (o : M%2=1) (c : complete A (k+1)) : table M E k := by
  intro r y z
  have u : 0< r := by omega
  have v : 0< base E := by unfold base;positivity
  apply RunIoto.high f.1 _ (dvd_mul_right _ _)
  apply c
  rw [mul_assoc]
  exact RunYomejima.covered f le_rfl o (show 0<2*(base E^k*r) by positivity)
    (by omega) (by omega)

theorem even (a : fits M E) (t : table M E k)
    (p : 0< s) (u : s≤2*M) (e : s%2=0) : repr (template M E) (k+1) s := by
  by_cases d : 2*base E^k∣s
  · obtain ⟨r,rfl⟩ := d
    by_cases v : E<2*r
    · have h : evens E⊆template M E :=
        fun _ b => RunImotojima.small a (mem_Icc.mp (mem_filter.mp b).1).1
          (mem_Icc.mp (mem_filter.mp b).1).2
      rw [mul_assoc] at u
      exact RunIoto.extend h (t _ v (by omega))
    have l : 1≤ r := Nat.pos_of_ne_zero (by rintro rfl;rw [mul_zero] at p;omega)
    rw [mul_comm 2,mul_assoc]
    exact repeat_base a (RunImotojima.small a (by omega) (by omega)) _
  exact low a p u e d

#print axioms repeat_base
#print axioms force
#print axioms even
end LocalLegendre.RunNishijima
