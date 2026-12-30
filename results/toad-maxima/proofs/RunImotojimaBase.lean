import RunHahajimaResult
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

def template (M E : ℕ) := (Icc 1 M).filter fun x => x≤E ∨ x%2=1
def band (M E : ℕ) := (Ioc M (M+E)).filter Nat.Prime
def fits (M E : ℕ) := 2≤E ∧ E≤M ∧ E%2=0
def capacity (M E : ℕ) := ∃j : ℕ, 2^j≤E ∧ 2*M ≤ 2^j*E
def full (M E : ℕ) (A : Finset ℕ) :=
  A ⊆ template M E ∧ E∈A ∧ ∀x : ℕ,1≤ x → x≤M → x%2=1 → x∈A

theorem inside (e : x∈template M E) : 1≤ x ∧ x≤M ∧ (x≤E ∨ x%2=1) := by
  obtain ⟨r,t⟩ := mem_filter.mp e
  exact ⟨(mem_Icc.mp r).1,(mem_Icc.mp r).2,t⟩

theorem small (a : fits M E) (p : 1≤ x) (b : x≤E) : x∈template M E :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨p,b.trans a.2.1⟩,Or.inl b⟩

theorem standard (a : fits M E) : full M E (template M E) :=
  ⟨Subset.rfl,small a (by have := a.1;omega) le_rfl,
    fun _ p b t => mem_filter.mpr ⟨mem_Icc.mpr ⟨p,b⟩,Or.inr t⟩⟩

theorem required (a : fits M E) (f : full M E A) : band M E ⊆ defect A := by
  intro p e
  obtain ⟨u,b⟩ := mem_filter.mp e
  obtain ⟨g,h⟩ := mem_Ioc.mp u
  obtain ⟨l,r,t⟩ := a
  have v := Nat.odd_iff.mp (b.odd_of_ne_two (by omega))
  refine Finset.mem_sdiff.mpr ⟨sum_pair f.2.1
    (f.2.2 (p-E) (by omega) (by omega) (by omega)) (by omega),?_⟩
  intro z
  obtain ⟨⟨x,y⟩,w,s⟩ := mem_image.mp z
  change x*y=p at s
  have i : x≤M := (inside (f.1 (mem_product.mp w).1)).2.1
  have k : y≤M := (inside (f.1 (mem_product.mp w).2)).2.1
  rcases Nat.prime_mul_iff.mp (s.symm ▸ b : (x*y).Prime) with ⟨_,rfl⟩|⟨_,rfl⟩
  · rw [mul_one] at s;omega
  rw [one_mul] at s;omega

#print axioms inside
#print axioms small
#print axioms standard
#print axioms required
end LocalLegendre.RunImotojima
