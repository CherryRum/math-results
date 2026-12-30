import RunKitaiotoResult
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


def holes (M : ℕ) (A : Finset ℕ) :=
  (Icc 1 M).filter fun x => x%2=1 ∧ x∉A

def gapCount (M : ℕ) (A : Finset ℕ) := (holes M A).card

theorem reflect (o : M%2=1) (d : gapCount M A≤ t)
    (g : 2*t< r) (l : r+2*t≤M) : 2*r∈sums A := by
  let a := max 1 (2*r-M)
  let x := fun i => a+2*i
  let y := fun i => 2*r-x i
  have b (i : ℕ) (v : i∈range (t+1)) :
      1≤ x i ∧ x i≤ r ∧ r≤ y i ∧ y i≤M ∧ x i+y i=2*r ∧ x i%2=1 ∧ y i%2=1 := by
    have := mem_range.mp v
    unfold y x a
    omega
  by_contra e
  let f := fun i => if x i∈A then y i else x i
  have c : (range (t+1)).card ≤ (holes M A).card := by
    apply card_le_card_of_injOn f
    · intro i v
      have u := b i v
      change (if x i∈A then y i else x i)∈holes M A
      split
      · rename_i h
        exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega,
          fun k => e (sum_pair h k (by omega))⟩
      rename_i h
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega,h⟩
    intro i p j q w
    have u := b i p
    have v := b j q
    unfold f at w
    have z : x i=x j := by split_ifs at w <;> omega
    unfold x at z
    omega
  rw [card_range] at c
  unfold gapCount at d
  omega

#print axioms reflect
end LocalLegendre.RunKazan
