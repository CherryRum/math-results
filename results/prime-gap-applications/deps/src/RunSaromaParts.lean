import RunSaromaHalves
noncomputable section
namespace LocalLegendre.RunSaroma
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (band count first second length mass Fits scale)
variable {G Z : ℕ → ℝ}


def inner (n F d : ℕ) := (band n F).filter fun i => i+d≤ n
def rightEnd (n F d : ℕ) := (band n F).filter fun i => ¬i+d≤ n
def leftEnd (n F d : ℕ) := (band n F).filter fun i => ¬n/F+d< i

theorem interior (l : i∈inner n F d) : i∈band n F ∧ i+d∈band n F := by
  obtain ⟨h,t⟩ := mem_filter.mp l
  exact ⟨h,mem_Ioc.mpr ⟨lt_of_lt_of_le (mem_Ioc.mp h).1 (by omega),t⟩⟩

theorem edges (n F d : ℕ) :
    (leftEnd n F d).card≤ d ∧ (rightEnd n F d).card≤ d := by
  have l₀ := Nat.zero_le (n/F)
  have u : leftEnd n F d⊆Ioc (n/F) (n/F+d) := fun i h =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,le_of_not_gt (mem_filter.mp h).2⟩
  have v : rightEnd n F d⊆Ioc (n-d) n := by
    intro i h
    obtain ⟨s,t⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_Ioc.mp s
    exact mem_Ioc.mpr ⟨by omega,b⟩
  have s := card_le_card u
  have t := card_le_card v
  rw [Nat.card_Ioc] at s t
  omega

theorem shift (n F d : ℕ) (Z G : ℕ → ℝ) :
    (∑i∈inner n F d,Z i*G (i+d))=
      ∑j∈band n F with n/F+d< j,Z (j-d)*G j := by
  have l₀ := Nat.zero_le (n/F)
  refine sum_bij' (fun i _ => i+d) (fun j _ => j-d) ?_ ?_ ?_ ?_ ?_
  · intro i h
    obtain ⟨a,b⟩ := interior h
    exact mem_filter.mpr ⟨b,Nat.add_lt_add_right (mem_Ioc.mp a).1 _⟩
  · intro j e
    obtain ⟨a,b⟩ := mem_filter.mp e
    obtain ⟨l,r⟩ := mem_Ioc.mp a
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro i _;omega
  · intro j h;have := (mem_filter.mp h).2;omega
  · intro i _;rw [Nat.add_sub_cancel]

theorem parts (n F d : ℕ) (Z G : ℕ → ℝ) :
    (∑i∈band n F,Z i*G i)-(∑i∈band n F,Z (i-d)*G i)=
    (∑i∈inner n F d,Z i*(G i-G (i+d)))+
      (∑i∈rightEnd n F d,Z i*G i)-(∑i∈leftEnd n F d,Z (i-d)*G i) := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib,shift,←sum_filter_add_sum_filter_not
    (band n F) (fun i => i+d≤ n) (fun i => Z i*G i),
    ←sum_filter_add_sum_filter_not (band n F) (fun i => n/F+d< i) (fun i => Z (i-d)*G i)]
  unfold inner rightEnd leftEnd
  ring

#print axioms interior
#print axioms edges
#print axioms shift
#print axioms parts
end LocalLegendre.RunSaroma
