import RunKuttaraSpace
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


theorem ends (s : Strip n c d i) (q : n^2≤ z) (u : z≤2*n^2) :
    c*n/2≤ z/(i+d) ∧ z/(i+d)≤ z/i ∧ z/i<4*c*n := by
  obtain ⟨p,_,e,_⟩ := extent s
  refine ⟨(Nat.le_div_iff_mul_le (by omega : 0< i+d)).mpr ?_,
    Nat.div_le_div_left (by omega) p,(Nat.div_lt_iff_lt_mul p).mpr ?_⟩
  · linarith only [q,Nat.mul_le_mul_right (i+d) (show c*n/2*2≤ c*n by omega),
      Nat.mul_le_mul_right n e]
  have t : 0< n := p.trans_le ((Nat.le_add_right _ _).trans s.endpt)
  linarith only [u,Nat.mul_lt_mul_of_pos_right s.lower t]

theorem width (s : Strip n c d i) (q : n^2≤ z) (u : z≤2*n^2) :
    z/i≤ z/(i+d)+8*c^2*d := by
  obtain ⟨_,l,j⟩ := ends s q u
  have p := (extent s).1
  have v : z<(z/(i+d)+1)*(i+d) := (Nat.div_lt_iff_lt_mul (by omega : 0< i+d)).mp
    (Nat.lt_succ_self _)
  have h : z/(i+d)+1≤4*c*n := by omega
  have a := Nat.mul_le_mul_right d h
  have b := Nat.mul_le_mul_left (4*c*d) s.lower.le
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul p]
  linarith only [v,a,b]

theorem fit (s : Strip n c d i) (q : n^2≤ z) (u : z≤2*n^2) :
    c*n/2≤ z/(i+d) ∧ z/(i+d)+spacing c≤32*(c*n/2) ∧
    z/(i+d)≤ z/i ∧ z/i≤ z/(i+d)+8*c^2*d := by
  obtain ⟨l,h,e⟩ := ends s q u
  have k := (size s.pos).2.1.trans s.small
  have r : 4*d≤ n := by
    linarith only [s.room,Nat.le_mul_of_pos_left d s.pos]
  have b := Nat.le_mul_of_pos_left n s.pos
  have v := (extent s).2.1
  rw [mul_assoc] at e
  exact ⟨l,by omega,h,width s q u⟩

theorem many (p : 0< c) (j : c^2≤ d) : (spacing c)^2≤8*c^2*d := by
  rw [sq (spacing c)]
  exact Nat.mul_le_mul ((size p).2.1.trans (Nat.le_mul_of_pos_left _ (by decide)))
    ((size p).2.1.trans j)

#print axioms ends
#print axioms width
#print axioms fit
#print axioms many
end LocalLegendre.RunKuttara
