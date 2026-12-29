import RunYakushidakeResult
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


def raw (n a b i : ℕ) := (i:ℝ)*second n a b i
def fluct (n d i : ℕ) := first n d i-(d:ℝ)
def meanLine (n F a b : ℕ) := ∑i∈band n F,raw n a b i
def centered (n F d a b : ℕ) :=
  mass n F d a b-(d:ℝ)*meanLine n F a b

theorem addCount (u : J≤K) (l : K≤M) : count J M=count J K+count K M := by
  have e : Ioc J M=Ioc J K ∪ Ioc K M := by
    ext x
    simp only [mem_Ioc,mem_union];omega
  have h : Disjoint (Ioc J K) (Ioc K M) := by
    rw [disjoint_left]
    exact fun n a b => (mem_Ioc.mp b).1.not_ge (mem_Ioc.mp a).2
  unfold count
  rw [e,filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _)),
    Nat.cast_add]

theorem halves (n d i : ℕ) :
    fluct n (2*d) i=fluct n d i+fluct n d (i-d) := by
  unfold fluct RunYakushidake.first
  rw [show i-2*d=i-d-d by omega,addCount (Nat.sub_le (i-d) d) (Nat.sub_le i d)]
  push_cast
  ring

theorem centered_eq (n F d a b : ℕ) :
    centered n F d a b=∑i∈band n F,fluct n d i*raw n a b i := by
  rw [centered,mass,meanLine,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold raw fluct
  ring

theorem diff (n F d a b : ℕ) :
    2*centered n F d a b-centered n F (2*d) a b=
      (∑i∈band n F,fluct n d i*raw n a b i)-
      (∑i∈band n F,fluct n d (i-d)*raw n a b i) := by
  rw [centered_eq,centered_eq,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [halves];ring

#print axioms addCount
#print axioms halves
#print axioms centered_eq
#print axioms diff
end LocalLegendre.RunSaroma
