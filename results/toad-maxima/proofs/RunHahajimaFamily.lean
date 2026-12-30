import RunHahajimaBasis
noncomputable section
namespace LocalLegendre.RunHahajima
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y s z : ℕ} {A : Finset ℕ}


def roof (n : ℕ) := n^2 - (n^2+1)%2
def outer (n : ℕ) := (Icc 1 (n^2)).filter fun x => x≤2*n ∨ x%2=1
def inner (n D : ℕ) := (outer n).filter fun x => x≤2*n ∨ x=roof n ∨ basic D x
def family (n D : ℕ) (A : Finset ℕ) := inner n D ⊆ A ∧ A ⊆ outer n
def sums (A : Finset ℕ) := (A ×ˢ A).image fun t => t.1+t.2
def products (A : Finset ℕ) := (A ×ˢ A).image fun t => t.1*t.2
def defect (A : Finset ℕ) := sums A \ products A
def primes (n : ℕ) := (Ioo (n^2) ((n+1)^2)).filter Nat.Prime
def toad (A : Finset ℕ) := A.Nonempty ∧ (∀x∈A,0< x) ∧ sums A ⊆ products A

theorem top (a : 4≤ n) :
    2*n≤ roof n ∧ roof n ≤ n^2 ∧ n^2≤ roof n+1 ∧ roof n%2=1 := by
  have h : 2*n+1≤ n^2 := by nlinarith
  unfold roof
  omega

theorem small (a : 4≤ n) (h : family n D A) (b : 1≤ x) (e : x≤2*n) : x∈A := by
  obtain ⟨l,r,_⟩ := top a
  exact h.1 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨b,by omega⟩,Or.inl e⟩,Or.inl e⟩)

theorem last (a : 4≤ n) (h : family n D A) : roof n∈A := by
  obtain ⟨l,r,_,v⟩ := top a
  exact h.1 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,r⟩,Or.inr v⟩,
    Or.inr (Or.inl rfl)⟩)

theorem kept (h : family n D A) (p : 1≤ x) (b : x≤ n^2)
    (e : Odd x) (r : basic D x) : x∈A :=
  h.1 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨p,b⟩,Or.inr (Nat.odd_iff.mp e)⟩,
    Or.inr (Or.inr r)⟩)

theorem inside (h : family n D A) (b : x∈A) :
    (1≤ x ∧ x≤ n^2) ∧ (x≤2*n ∨ x%2=1) := by
  obtain ⟨g,t⟩ := mem_filter.mp (h.2 b)
  exact ⟨mem_Icc.mp g,t⟩

theorem pair (a : x∈A) (b : y∈A) (e : s=x*y) : s∈products A :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨a,b⟩,e.symm⟩

theorem sum_pair (a : x∈A) (b : y∈A) (e : s=x+y) : s∈sums A :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨a,b⟩,e.symm⟩

#print axioms top
#print axioms small
#print axioms last
#print axioms kept
#print axioms inside
#print axioms pair
#print axioms sum_pair
end LocalLegendre.RunHahajima
