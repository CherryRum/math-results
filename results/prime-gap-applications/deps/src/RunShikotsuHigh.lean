import RunShikotsuAccess
noncomputable section
namespace LocalLegendre.RunShikotsu
open Finset Filter Real MeasureTheory
open PrimeGaps (RealWeil)
open scoped ContDiff ComplexConjugate Real ArithmeticFunction
open RunNami
open PrimeGaps.Wings (wt wt_nonneg)
open RunClove RunThyme
open RunTulsi (kernel)
variable {J K U V s : ℕ} {Y α u v : ℝ} {S : Finset ℕ} {x : ℕ → ℝ}
open scoped Classical Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {N n m p q r M D d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C δ κ ρ θ : ℝ}


variable {R A B : ℕ → ℕ}
open RunKitadake (Around)

open RunAinodake (Size fit bounds Place Spaced rad scale step)
open RunTulsi (shrink swap)

variable {w : ℕ}

open RunShiomidake (Panel)

open RunArakawadake (rest residual)

open RunWarusawa (variance dev)

open RunHiziridake (Family moment rangeRow)

open RunHokendake (dyad diff)
open RunSaroma (discrepancy)
variable {F E h t : ℕ}

open RunMashu (full windows)

open RunAkan (apart)
variable {c z : ℕ}

open RunYakushidake (first second mass band Fits)
open RunSaroma (inner jump fluct raw meanLine)
open RunKuttara (Strip)
open RunKussharo (high low finalCost)
variable {G : ℕ → ℝ}


def budget : ℝ := 2200000000000

theorem quotient (g : Prepared n F K D) (v : d≤D) (s : F^2≤ d)
    (q : n^2≤ z) (u : z≤2*n^2) :
    rating n F (inner n F d) (fun i => ((i:ℝ)*jump n z d i)^2)
      (1100000000000*(n:ℝ)^3*d*(log n)^2) := by
  intro c p l P y h
  have j : c^2≤ d := (Nat.pow_le_pow_left l 2).trans s
  have m : 0< d := (by positivity : 0< c^2).trans_le j
  have r (i) (k : i∈P) : Strip n c d i :=
    ⟨(h i k).1,(h i k).2,(mem_filter.mp (y k)).2,by
      linarith only [(localWidth g p l v).1],j,p⟩
  exact RunKuttara.weighted p j q u r (rightBand g p l (by positivity) (by gcongr))

theorem upper (g : Prepared n (2^k) K D) (v : d≤D) (s : (2^k)^2≤ d)
    (q : n^2≤ z) (u : z≤2*n^2) :
    high n (2^k) d z budget := by
  have t := geometric (quotient g v s q u) (by positivity) (filter_subset _ _)
  exact t.trans_eq (by unfold budget;ring)

#print axioms quotient
#print axioms upper
end LocalLegendre.RunShikotsu
