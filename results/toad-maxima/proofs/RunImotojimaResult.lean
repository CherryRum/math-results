import RunImotojimaFactor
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

theorem identity (a : fits M E) (c : capacity M E) :
    defect (template M E) = band M E := by
  refine Subset.antisymm ?_ (required a (standard a))
  intro s e
  obtain ⟨q,t⟩ := Finset.mem_sdiff.mp e
  obtain ⟨⟨x,y⟩,v,g⟩ := mem_image.mp q
  change x+y=s at g
  have u : x∈template M E := (mem_product.mp v).1
  have r : y∈template M E := (mem_product.mp v).2
  have h := inside u
  have k := inside r
  by_cases z : s%2=0
  · exact False.elim (t (even_product a c (by omega) (by omega) z))
  exact of_not_not fun b => t (odd_product a (by omega) (by omega) (by omega) b)

theorem gap (a : fits M E) (f : full M E A) (t : toad A) : band M E = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x e
  have y := Finset.mem_sdiff.mp (required a f e)
  exact y.2 (t.2.2 y.1)

theorem equivalence (a : fits M E) (c : capacity M E) :
    (∃A, full M E A ∧ toad A) ↔ band M E = ∅ := by
  constructor
  · rintro ⟨A,f,t⟩
    exact gap a f t
  intro g
  have h := standard a
  refine ⟨_,h,⟨_,h.2.1⟩,fun _ e => (inside e).1,?_⟩
  intro s e
  by_contra v
  have y : s∈defect (template M E) := Finset.mem_sdiff.mpr ⟨e,v⟩
  rw [identity a c,g] at y
  exact notMem_empty _ y

#print axioms identity
#print axioms gap
#print axioms equivalence
end LocalLegendre.RunImotojima
