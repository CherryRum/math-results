import RunAkanResult
noncomputable section
namespace LocalLegendre.RunKuttara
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


def spacing (c : ℕ) := max 1 (c^2/4)

structure Strip (n c d i : ℕ) : Prop where
  lower : n<2*c*i
  upper : c*i≤ n
  endpt : i+d≤ n
  room : 4*c*d≤ n
  small : c^2≤ d
  pos : 0< c

theorem size (p : 0< c) :
    0< spacing c ∧ spacing c≤ c^2 ∧ c^2≤8*spacing c := by
  have := Nat.one_le_pow 2 c p
  unfold spacing
  omega

theorem square (l : i≤ n) (u : c*i≤2*n) : spacing c*i^2≤ n^2 := by
  unfold spacing
  rcases le_total (c^2/4) 1 with h|h
  · rw [max_eq_left h,one_mul]
    exact Nat.pow_le_pow_left l 2
  rw [max_eq_right h]
  have y := Nat.mul_le_mul_right (i^2) (show c^2/4*4≤ c^2 by omega)
  have t := Nat.pow_le_pow_left u 2
  linarith only [y,t]

theorem divide (q : n^2≤ z) (p : 0< i) (l : i< j) (u : j≤ n) (g : c*j≤2*n) :
    z/j+spacing c≤ z/i := by
  have h : spacing c*j≤ z/j := (Nat.le_div_iff_mul_le (by omega : 0< j)).mpr
    (by rw [mul_assoc,←sq];exact (square u g).trans q)
  have e := Nat.mul_le_mul_left (z/j) (show i+1≤ j from l)
  apply (Nat.le_div_iff_mul_le p).mpr
  linarith only [h,e,Nat.mul_le_mul_left (spacing c) l.le,Nat.div_mul_le_self z j]

theorem extent (s : Strip n c d i) :
    0< i ∧ 0< d ∧ c*(i+d)≤2*n ∧ c*i≤2*n := by
  have p : i≠0 := by
    intro h
    have k := s.lower
    rw [h,mul_zero] at k
    omega
  have v := Nat.one_le_pow 2 c s.pos
  exact ⟨by omega,v.trans s.small,by linarith only [s.upper,s.room],by linarith only [s.upper]⟩

theorem gaps (q : n^2≤ z) (s : ∀i∈S,Strip n c d i) :
    apart S (fun i => z/(i+d)) (spacing c) ∧ apart S (fun i => z/i) (spacing c) := by
  constructor
  · intro i a j b l
    have p := (extent (s i a)).1
    exact divide q (by omega) (Nat.add_lt_add_right l d) (s j b).endpt (extent (s j b)).2.2.1
  intro i a j b l
  exact divide q (extent (s i a)).1 l ((Nat.le_add_right j d).trans (s j b).endpt)
    (extent (s j b)).2.2.2

#print axioms size
#print axioms square
#print axioms divide
#print axioms extent
#print axioms gaps
end LocalLegendre.RunKuttara
