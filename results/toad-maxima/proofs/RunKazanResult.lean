import RunKazanShadow
noncomputable section
namespace LocalLegendre.RunKazan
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

open RunNishijima (table)

open RunKitaioto (cut)


theorem coarse (o : M%2=1) (u : A⊆template M E) (d : gapCount M A≤ t)
    (c : complete A h) : M< base E^h+4*t := by
  let L := base E^h
  let r := L*(2*t/L+1)
  have p : 0<L := by unfold L base;positivity
  have g : 2*t< r := Nat.lt_mul_div_succ _ p
  have b : r≤2*t+L := by
    unfold r
    rw [mul_add,mul_one,mul_comm]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  by_contra! w
  change L+4*t≤M at w
  have v := reflect o d g (by omega)
  apply RunIoto.cap u (c _ v)
  exact ⟨2*t/L+1,(mul_assoc _ _ _).symm⟩

theorem stable (a : fits M E) (o : M%2=1) (u : A⊆template M E)
    (d : gapCount M A≤ t) (b : 8*t≤M) (c : complete A (k+1)) :
    M< base E^k*cut E k+2*t := by
  have l := coarse o u d c
  rw [pow_succ] at l
  have w := (RunYomejima.bounds (le_trans (by norm_num) a.1)).1
  have v := (RunKitaioto.bounds E k).1
  have z := Nat.mul_le_mul_left (base E^k) (show base E≤2*cut E k by omega)
  rw [mul_left_comm] at z
  have y : 2*t< base E^k*cut E k := by omega
  by_contra! r
  have h := c _ (reflect o d y r)
  rw [←mul_assoc] at h
  exact (RunKitaioto.spec E k).2 (RunIoto.high u h (dvd_mul_right _ _))

theorem joint (a : fits M E) (o : M%2=1) (u : A⊆template M E) (e : E∈A)
    (d : gapCount M A≤ t) (b : 8*t≤M) (c : complete A (k+1)) :
    (band M E).card≤ t ∧ M< base E^k*cut E k+2*t ∧
    ∀p∈band M E,(band M (p-M)).card+(tail M p E A).card≤ t := by
  refine ⟨(cost a u e c).trans d,stable a o u d b c,?_⟩
  intro p y
  obtain ⟨w,f⟩ := mem_filter.mp y
  exact (budget a u e c f (mem_Ioc.mp w).1 (mem_Ioc.mp w).2).trans d

#print axioms coarse
#print axioms stable
#print axioms joint
end LocalLegendre.RunKazan
