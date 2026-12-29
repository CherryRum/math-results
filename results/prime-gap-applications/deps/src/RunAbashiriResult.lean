import RunAbashiriError
noncomputable section
namespace LocalLegendre.RunAbashiri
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

open RunSaroma (fluct centered meanLine raw inner rightEnd leftEnd floorLoss discrepancy jump interior)


def mixed (n F d a : ℕ) :=
  ∑i∈inner n F d,fluct n d i*((i:ℝ)*jump n a d i)

theorem clean (g : Frame n F M a b) (y : (d:ℝ)*M*log n≤ n) :
    |2*centered n F d a b-centered n F (2*d) a b-
      (mixed n F d b-mixed n F d a)|≤5*unitCost n d := by
  obtain ⟨u,t⟩ := RunSaroma.edges n F d
  have r := endCap g y (show rightEnd n F d⊆band n F from filter_subset _ _) t id
  have l := endCap g y (show leftEnd n F d⊆band n F from filter_subset _ _) u (fun i => i-d)
  have z := total g y
  simp only [id_eq] at r
  have v (i : ℕ) :
      fluct n d i*((i:ℝ)*(jump n b d i-jump n a d i)+
        (floorLoss a b i-floorLoss a b (i+d))-
        d*(second n a b (i+d)-length a b (i+d)))=
      (fluct n d i*((i:ℝ)*jump n b d i)-fluct n d i*((i:ℝ)*jump n a d i))+
        fluct n d i*drift n d a b i := by unfold drift;ring
  rw [RunSaroma.layer n F d a b g.order]
  simp only [v,sum_add_distrib,sum_sub_distrib,mixed]
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp r).1,(abs_le.mp r).2,(abs_le.mp l).1,
    (abs_le.mp l).2,(abs_le.mp z).1,(abs_le.mp z).2]

theorem transfer (g : Frame n F M a b) (y : (d:ℝ)*M*log n≤ n)
    (u : |mixed n F d a|≤C*unitCost n d) (v : |mixed n F d b|≤C*unitCost n d) :
    |2*centered n F d a b-centered n F (2*d) a b|≤(2*C+5)*unitCost n d := by
  obtain ⟨j,k⟩ := abs_le.mp (clean g y)
  rw [abs_le]
  constructor <;> linarith only [j,k,(abs_le.mp u).1,(abs_le.mp u).2,
    (abs_le.mp v).1,(abs_le.mp v).2]

#print axioms clean
#print axioms transfer
end LocalLegendre.RunAbashiri
