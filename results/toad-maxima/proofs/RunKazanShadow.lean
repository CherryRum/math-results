import RunKazanReflect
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


def tail (M p E : ℕ) (A : Finset ℕ) :=
  A.filter fun x => x%2=0 ∧ p≤M+x ∧ x<E

theorem shadow (u : A⊆template M E) (c : complete A h)
    (w : x∈A) (f : x%2=0) (b : p.Prime) (z : p≠2) (l : M< p) (j : p≤M+x) :
    p-x∈holes M A := by
  have o := Nat.odd_iff.mp (b.odd_of_ne_two z)
  have v := RunImotojima.inside (u w)
  refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega,?_⟩
  intro g
  have s := RunIoto.prime b (c p (sum_pair w g (by omega)))
  exact l.not_ge (RunImotojima.inside (u s)).2.1

theorem cost (a : fits M E) (u : A⊆template M E) (e : E∈A) (c : complete A h) :
    (band M E).card ≤ gapCount M A := by
  apply card_le_card_of_injOn (fun p => p-E)
  · intro p w
    obtain ⟨v,b⟩ := mem_filter.mp w
    obtain ⟨l,r⟩ := mem_Ioc.mp v
    exact shadow u c e a.2.2 b (by unfold fits at a;omega) l r
  intro p i q j w
  have t := mem_Ioc.mp (mem_filter.mp i).1
  have s := mem_Ioc.mp (mem_filter.mp j).1
  change p-E=q-E at w
  unfold fits at a
  omega

theorem budget (a : fits M E) (u : A⊆template M E) (e : E∈A) (c : complete A h)
    (b : p.Prime) (l : M< p) (w₀ : p≤M+E) :
    (band M (p-M)).card + (tail M p E A).card ≤ gapCount M A := by
  have y := a.2.2
  unfold fits at a
  let H := holes M A
  have r : (band M (p-M)).card ≤ (H.filter fun x => x≤ p-E).card := by
    apply card_le_card_of_injOn (fun q => q-E)
    · intro q w
      obtain ⟨v,t⟩ := mem_filter.mp w
      obtain ⟨i,j⟩ := mem_Ioc.mp v
      change q-E∈H.filter _
      exact mem_filter.mpr ⟨shadow u c e y t (by omega) i (by omega),by omega⟩
    intro q i k j w
    have v := mem_Ioc.mp (mem_filter.mp i).1
    have f := mem_Ioc.mp (mem_filter.mp j).1
    change q-E=k-E at w
    omega
  have s : (tail M p E A).card ≤ (H.filter fun x => ¬x≤ p-E).card := by
    apply card_le_card_of_injOn (fun x => p-x)
    · intro x w
      obtain ⟨v,o,i,j⟩ := mem_filter.mp w
      change p-x∈H.filter _
      exact mem_filter.mpr ⟨shadow u c v o b (by omega) l i,by omega⟩
    intro x i k j w
    have v := (mem_filter.mp i).2
    have f := (mem_filter.mp j).2
    change p-x=p-k at w
    omega
  exact (Nat.add_le_add r s).trans_eq (card_filter_add_card_filter_not _)

#print axioms shadow
#print axioms cost
#print axioms budget
end LocalLegendre.RunKazan
