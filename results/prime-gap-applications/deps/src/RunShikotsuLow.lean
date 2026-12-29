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


theorem contain (s : part n c i) (p : 0< c) (u : 0< d) (v : 8*c*d≤ n) :
    n/(4*c)≤ i-d ∧ i-d≤32*(n/(4*c)) ∧ d≤ i := by
  have t := (Nat.div_lt_iff_lt_mul (by positivity : 0<4*c)).mp (Nat.lt_succ_self (n/(4*c)))
  have a := Nat.div_mul_le_self n (4*c)
  have b := Nat.mul_le_mul_left c (show 1≤ d from u)
  have y : n/(4*c)+d≤ i := by
    apply Nat.le_of_mul_le_mul_left _ p
    linarith only [a,v,s.1]
  have z : i≤32*(n/(4*c)) := by
    apply Nat.le_of_mul_le_mul_left _ p
    linarith only [s.2,v,t,b]
  omega

theorem firstRated (g : Prepared n F K D) (u : 0< d) (v : d≤D) :
    rating n F (band n F) (fun i => (fluct n d i)^2)
      (8060000000*n*d*(log n)^2) := by
  intro c p l P _ e
  have y (i) (j : i∈P) := contain (e i j) p u (localWidth g p l v).1
  have t : Set.InjOn (fun i => i-d) P := by
    intro i a j b h
    have := (y i a).2.2
    have := (y j b).2.2
    dsimp at h
    omega
  have m := leftBand g p l u v P _ id t (Set.injOn_id _) (fun i j =>
    ⟨(y i j).1,(y i j).2.1,Nat.sub_le _ _,by have := (y i j).2.2;dsimp;omega⟩)
  have b (i) (j : i∈P) :
      (fluct n d i)^2=(discrepancy n (i-d) (id i))^2 := by
    rw [discrepancy,fluct,RunYakushidake.first,id_eq,Nat.cast_sub (y i j).2.2,
      sub_sub_cancel]
  rw [sum_congr rfl b]
  apply le_trans (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) c))
  have r : (c:ℝ)*(↑(n/(4*c):ℕ):ℝ)≤ n := by
    exact_mod_cast (show c*(n/(4*c))≤ n by linarith only [Nat.div_mul_le_self n (4*c)])
  linarith only [mul_le_mul_of_nonneg_right r (by positivity : 0≤(d:ℝ)*(log n)^2)]

#print axioms contain
#print axioms firstRated
end LocalLegendre.RunShikotsu
