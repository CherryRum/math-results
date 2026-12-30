import RunHahajimaOdd
noncomputable section
namespace LocalLegendre.RunHahajima
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y s z : ℕ} {A : Finset ℕ}


def valid (n D : ℕ) := 4≤ n ∧ 1≤D ∧ D≤ n ∧ n^2+2*n≤D^3

theorem identity (v : valid n D) (h : family n D A) : defect A = primes n :=
  Subset.antisymm (no_extra v.1 h v.2.1 v.2.2.1 v.2.2.2) (missing v.1 h)

theorem equivalence (v : valid n D) (h : family n D A) :
    toad A ↔ primes n = ∅ := by
  rw [←identity v h]
  constructor
  · intro r
    apply eq_empty_of_forall_notMem
    intro x e
    exact (Finset.mem_sdiff.mp e).2 (r.2.2 (Finset.mem_sdiff.mp e).1)
  intro e
  refine ⟨⟨_,last v.1 h⟩,fun _ g => (inside h g).1.1,?_⟩
  intro x u
  by_contra t
  have y : x∈defect A := Finset.mem_sdiff.mpr ⟨u,t⟩
  rw [e] at y
  exact notMem_empty _ y

theorem maximum (v : valid n D) (h : family n D A) :
    roof n ∈ A ∧ ∀x∈A,x ≤ roof n := by
  refine ⟨last v.1 h,fun x e => ?_⟩
  have y := inside h e
  have t := top v.1
  omega

theorem default_valid (h : 4≤ n) : valid n n := by
  refine ⟨h,by omega,le_rfl,?_⟩
  have e : 2*n≤ n^2 := by nlinarith
  nlinarith only [Nat.mul_le_mul_right (n^2) h,e,Nat.zero_le (n^2)]

#print axioms identity
#print axioms equivalence
#print axioms maximum
#print axioms default_valid
end LocalLegendre.RunHahajima
