import RunYomejimaResult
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

def repr (A : Finset ℕ) : ℕ → ℕ → Prop
  | 0, s => s=1
  | k+1, s => ∃x∈A, ∃y,repr A k y ∧ s=x*y

def complete (A : Finset ℕ) (h : ℕ) := ∀s∈sums A, repr A h s
def evens (E : ℕ) := (Icc 1 E).filter fun x => x%2=0

theorem zero : repr A 0 s ↔ s=1 := by rw [repr]

theorem step : repr A (k+1) s ↔ ∃x∈A, ∃y,repr A k y ∧ s=x*y := by rw [repr]

theorem one : repr A 1 s ↔ s∈A := by
  rw [step]
  simp [zero]

theorem two : repr A 2 s ↔ s∈products A := by
  rw [step]
  constructor
  · rintro ⟨x,u,y,v,g⟩
    exact pair u (one.mp v) g
  intro v
  obtain ⟨⟨x,y⟩,w,t⟩ := mem_image.mp v
  exact ⟨_,(mem_product.mp w).1,_,one.mpr (mem_product.mp w).2,t.symm⟩

theorem extend (u : A⊆F) (v : repr A k s) : repr F k s := by
  induction k generalizing s with
  | zero => exact zero.mpr (zero.mp v)
  | succ k ih =>
    obtain ⟨x,b,y,w,t⟩ := step.mp v
    exact step.mpr ⟨x,u b,y,ih w,t⟩

theorem pad (u : 1∈A) (v : repr A k s) (g : k≤ h) : repr A h s := by
  induction g with
  | refl => exact v
  | step _ ih => exact step.mpr ⟨1,u,_,ih,(one_mul _).symm⟩

theorem prime (p₀ : p.Prime) (v : repr A k p) : p∈A := by
  induction k with
  | zero => exact False.elim (p₀.ne_one (zero.mp v))
  | succ k ih =>
    obtain ⟨x,u,y,w,t⟩ := step.mp v
    rcases Nat.prime_mul_iff.mp (t ▸ p₀ : (x*y).Prime) with ⟨_,rfl⟩|⟨_,rfl⟩
    · rwa [t,mul_one]
    rw [one_mul] at t
    exact ih (t.symm ▸ w)

theorem clean (a : fits M E) (f : full M E A) (c : complete A k) :
    band M E=∅ := by
  apply eq_empty_of_forall_notMem
  intro p v
  have o := Finset.mem_sdiff.mp (RunImotojima.required a f v)
  have z := prime (mem_filter.mp v).2 (c p o.1)
  exact (mem_Ioc.mp (mem_filter.mp v).1).1.not_ge (RunImotojima.inside (f.1 z)).2.1

#print axioms zero
#print axioms step
#print axioms one
#print axioms two
#print axioms extend
#print axioms pad
#print axioms prime
#print axioms clean
end LocalLegendre.RunIoto
