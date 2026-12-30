import RunKitaiotoCut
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

theorem threshold (a : fits M E) (o : M%2=1) (l : 1≤ k) :
    (∃A, full M E A ∧ complete A (k+1)) ↔
      band M E=∅ ∧ M< base E^k*cut E k := by
  rw [RunNishijima.criterion a o l,exact_table]

theorem two_factors (a : fits M E) (o : M%2=1) :
    (∃A, full M E A ∧ toad A) ↔ band M E=∅ ∧ M< base E*cut E 1 := by
  rw [RunNishijima.two_factors a o,exact_table,pow_one]

theorem first (a : fits M E) (o : M%2=1) (l : 1≤ k) (g : band M E=∅)
    (u : base E^k≤M) (v : M< base E^(k+1)) :
    (∀A h,full M E A → complete A h → k< h) ∧
    complete (template M E) (k+2) ∧
    (complete (template M E) (k+1) ↔ M< base E^k*cut E k) := by
  have b := (RunYomejima.bounds (le_trans (by norm_num) a.1)).2
  have r := (bounds E (k+1)).1
  have s : M< base E^(k+1)*cut E (k+1) :=
    v.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨?_,RunNishijima.build a (by omega) g (exact_table.mpr s),?_⟩
  · intro A h f c
    by_contra! y
    exact (RunIoto.ceiling f c le_rfl o).not_ge
      ((Nat.pow_le_pow_right (by omega) y).trans u)
  exact ⟨fun c => ((threshold a o l).mp ⟨_,RunImotojima.standard a,c⟩).2,
    fun z => RunNishijima.build a l g (exact_table.mpr z)⟩

#print axioms threshold
#print axioms two_factors
#print axioms first
end LocalLegendre.RunKitaioto
