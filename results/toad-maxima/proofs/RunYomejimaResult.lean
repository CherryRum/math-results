import RunYomejimaBarrier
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

theorem forbidden (a : 1≤E) (v : A⊆template M E)
    (h : p.Prime) (g : E<2*p) (o : p≠2) : 2*base E*p ∉ products A := by
  intro e
  obtain ⟨⟨x,y⟩,r,t⟩ := mem_image.mp e
  change x*y=2*base E*p at t
  obtain ⟨i,_,s⟩ := RunImotojima.inside (v (mem_product.mp r).1)
  obtain ⟨k,_,z⟩ := RunImotojima.inside (v (mem_product.mp r).2)
  have u := split a k z (x:=x) ⟨_,t⟩
  have w := split a i s (x:=y) ⟨_,(mul_comm y x).trans t⟩
  have b : p∣x*y := by rw [t];exact dvd_mul_left _ _
  exact ((h.dvd_mul).mp b).elim (large h g o i s u) (large h g o k z w)

theorem covered (f : full M E A) (b : R≤M) (r : R%2=1)
    (u : 1≤ s) (e : s%2=0) (l : s≤2*R) : s∈sums A := by
  by_cases y : s≤R
  · exact sum_pair (f.2.2 1 le_rfl (by omega) rfl)
      (f.2.2 (s-1) (by omega) (by omega) (by omega)) (by omega)
  exact sum_pair (f.2.2 R (by omega) b r)
    (f.2.2 (s-R) (by omega) (by omega) (by omega)) (by omega)

theorem necessary (a : fits M E) (f : full M E A) (t : toad A)
    (b : R≤M) (r : R%2=1) (h : p.Prime) (g : E<2*p) (o : p≠2) :
    R < base E*p := by
  by_contra! y
  have u : 1≤E := le_trans (by norm_num) a.1
  have k := h.pos
  have j := (bounds u).2
  apply forbidden u f.1 h g o
  apply t.2.2
  rw [mul_assoc]
  have : 0< base E := by omega
  exact covered f b r (show 0<2*(base E*p) by positivity) (by omega) (by omega)

theorem enough (a : fits M E) (h : 2*M≤ base E*E) :
    defect (template M E) = band M E :=
  RunImotojima.identity a ⟨Nat.log 2 E,(bounds (le_trans (by norm_num) a.1)).1,h⟩

#print axioms forbidden
#print axioms covered
#print axioms necessary
#print axioms enough
end LocalLegendre.RunYomejima
