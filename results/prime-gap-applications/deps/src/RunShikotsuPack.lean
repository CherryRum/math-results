import RunKuttaraResult
import RunKussharoResult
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


def part (n c i : ℕ) := n<2*c*i ∧ c*i≤ n

def rating (n F : ℕ) (S : Finset ℕ) (G : ℕ → ℝ) (L : ℝ) :=
  ∀c : ℕ,0< c → c≤F → ∀P : Finset ℕ,P⊆S → (∀i∈P,part n c i) →
    (c:ℝ)*(∑i∈P,G i)≤L

theorem pack (g : rating n (2^k) S G L)
    (s : ∀i∈S,n<2^k*i ∧ i≤ n) :
    (↑(2^k:ℕ):ℝ)*(∑i∈S,G i)≤(2*(↑(2^k:ℕ):ℝ)-2)*L := by
  induction k generalizing S with
  | zero =>
    have z : S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i h
      obtain ⟨a,b⟩ := s i h
      simp only [pow_zero,one_mul] at a
      omega
    rw [z,sum_empty];norm_num
  | succ k ih =>
    let P := S.filter fun i => n<2^k*i
    let Q := S.filter fun i => ¬n<2^k*i
    have a : P⊆S := filter_subset _ _
    have b : Q⊆S := filter_subset _ _
    have u : 2^k≤(2:ℕ)^(k+1) := by rw [pow_succ];omega
    have v : rating n (2^k) P G L := fun c p y T t => g c p (y.trans u) T (t.trans a)
    have l := ih v (fun i j => ⟨(mem_filter.mp j).2,(s i (a j)).2⟩)
    have r := g (2^k) (by positivity) u Q b (fun i h =>
      ⟨by rw [←pow_succ'];exact (s i (b h)).1,le_of_not_gt (mem_filter.mp h).2⟩)
    rw [←sum_filter_add_sum_filter_not S (fun i => n<2^k*i),pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    change _*((∑i∈P,G i)+∑i∈Q,G i)≤_
    linarith only [l,r]

theorem geometric (g : rating n (2^k) S G L) (p : 0≤L)
    (s : S⊆band n (2^k)) : ∑i∈S,G i≤2*L := by
  have y (i) (j : i∈S) : n<2^k*i ∧ i≤ n := by
    obtain ⟨l,r⟩ := mem_Ioc.mp (s j)
    rw [mul_comm]
    exact ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mp l,r⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0<(↑(2^k:ℕ):ℝ))
  linarith only [pack g y,p]

#print axioms pack
#print axioms geometric
end LocalLegendre.RunShikotsu
