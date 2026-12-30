import RunNishijimaResult
noncomputable section
namespace LocalLegendre.RunKitaioto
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

def missing (E k r : ℕ) := E<2*r ∧ ¬repr (evens E) (k+1) (2*base E^k*r)

theorem subset (E : ℕ) : evens E⊆template E E := by
  intro x t
  have u := (mem_filter.mp t).1
  exact mem_filter.mpr ⟨u,Or.inl (mem_Icc.mp u).2⟩

theorem upper (E k : ℕ) : missing E k (base E) := by
  have h := Nat.lt_pow_succ_log_self (show 1<2 by norm_num) E
  rw [pow_succ',←base] at h
  refine ⟨h,fun t => RunIoto.cap (subset E) t ?_⟩
  rw [mul_assoc,←pow_succ]

def cut (E k : ℕ) := Nat.find (show ∃r,missing E k r from ⟨_,upper E k⟩)

theorem spec (E k : ℕ) : missing E k (cut E k) := Nat.find_spec _

theorem minimal (g : missing E k r) : cut E k≤ r := Nat.find_min' _ g

theorem bounds (E k : ℕ) : E<2*cut E k ∧ cut E k≤ base E :=
  ⟨(spec E k).1,minimal (upper E k)⟩

theorem prime_bound (g : E<2*p) (h : p.Prime) (o : p≠2) (k : ℕ) : cut E k≤ p :=
  minimal ⟨g,RunIoto.forbidden (subset E) g h o⟩

theorem exact_table : table M E k ↔ M< base E^k*cut E k := by
  constructor
  · intro h
    exact lt_of_not_ge fun z => (spec E k).2 (h _ (spec E k).1 z)
  intro h r y w
  by_contra t
  have b := minimal (E:=E) (k:=k) (r:=r) ⟨y,t⟩
  exact h.not_ge ((Nat.mul_le_mul_left _ b).trans w)

#print axioms subset
#print axioms upper
#print axioms spec
#print axioms minimal
#print axioms bounds
#print axioms prime_bound
#print axioms exact_table
end LocalLegendre.RunKitaioto
