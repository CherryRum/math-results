import RunShikotsuPack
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


structure Prepared (n F K D : ℕ) : Prop where
  input : full n (32*F) K
  room : 8*F*D≤ n
  size : (↑(8*F^2*D:ℕ):ℝ)≤K*(log n)^2
  pos : 0<D
  cut : 0<F

theorem localWidth (g : Prepared n F K D) (p : 0< c) (l : c≤F) (v : d≤D) :
    8*c*d≤ n ∧ (↑(8*c^2*d:ℕ):ℝ)≤K*(log n)^2 :=
  ⟨le_trans (by gcongr) g.room,le_trans (by gcongr) g.size⟩

theorem rightBand (g : Prepared n F K D) (p : 0< c) (l : c≤F)
    (u : 0< w) (s : w≤8*F^2*D) :
    windows n (c*n/2) (32*(c*n/2)) w 8060000000 := by
  have r : 8≤ n := by
    linarith only [g.room,Nat.le_mul_of_pos_left D g.cut,g.pos]
  have j := Nat.le_mul_of_pos_left n p
  have t : n≤32*(c*n/2) := by omega
  have b : n≤32*F*(c*n/2) := by
    rw [mul_assoc]
    exact t.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ g.cut))
  exact g.input _ _ b (by rw [mul_assoc];exact Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ l))) u
    ((Nat.cast_le.mpr s).trans g.size)

theorem leftBand (g : Prepared n F K D) (p : 0< c) (l : c≤F)
    (u : 0< d) (s : d≤D) :
    windows n (n/(4*c)) (32*(n/(4*c))) d 8060000000 := by
  have r := (localWidth g p l s).1
  have t := (Nat.div_lt_iff_lt_mul (by positivity : 0<4*c)).mp
    (Nat.lt_succ_self (n/(4*c)))
  have v : n≤32*F*(n/(4*c)) := by
    linarith only [t,r,Nat.mul_le_mul_right (n/(4*c)) l,
      Nat.mul_le_mul_left c (show 1≤ d from u)]
  have a : d≤8*F^2*D := s.trans (Nat.le_mul_of_pos_left _ (by have := g.cut;positivity))
  exact g.input _ _ v (by rw [mul_assoc];exact Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ g.cut))) u
    ((Nat.cast_le.mpr a).trans g.size)

#print axioms localWidth
#print axioms rightBand
#print axioms leftBand
end LocalLegendre.RunShikotsu
