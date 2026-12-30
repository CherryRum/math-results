import RunIotoValuation
noncomputable section
namespace LocalLegendre.RunIoto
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

theorem evens_prime (t : repr (evens E) k s) (g : E<2*p)
    (h : p.Prime) (o : p≠2) : ¬p∣s := by
  induction k generalizing s with
  | zero =>
    rw [zero.mp t]
    exact fun e => h.ne_one (Nat.eq_one_of_dvd_one e)
  | succ k ih =>
    obtain ⟨x,u,y,b,rfl⟩ := step.mp t
    obtain ⟨v,w⟩ := mem_filter.mp u
    obtain ⟨q,l⟩ := mem_Icc.mp v
    exact fun d => ((h.dvd_mul).mp d).elim (RunYomejima.large h g o q (Or.inl l) w) (ih b)

theorem forbidden (u : A⊆template M E) (g : E<2*p) (h : p.Prime) (o : p≠2) :
    ¬repr A (k+1) (2*base E^k*p) := by
  intro t
  exact evens_prime (high u t (dvd_mul_right _ _)) g h o (dvd_mul_left _ _)

theorem necessary (f : full M E A) (t : complete A (k+1))
    (b : R≤M) (r : R%2=1) (h : p.Prime) (g : E<2*p) (o : p≠2) :
    R < base E^k*p := by
  by_contra! y
  have v := h.pos
  have j : 0< base E := by unfold base;positivity
  apply forbidden (k:=k) f.1 g h o
  apply t
  rw [mul_assoc]
  exact RunYomejima.covered f b r (show 0<2*(base E^k*p) by positivity) (by omega) (by omega)

theorem ceiling (f : full M E A) (t : complete A k)
    (b : R≤M) (r : R%2=1) : R < base E^k := by
  by_contra! y
  have j : 0< base E := by unfold base;positivity
  have h := RunYomejima.covered f b r (show 0<2*base E^k by positivity) (by omega) (by omega)
  exact cap f.1 (t _ h) (dvd_refl _)

#print axioms evens_prime
#print axioms forbidden
#print axioms necessary
#print axioms ceiling
end LocalLegendre.RunIoto
