import RunShikotsuResult
noncomputable section
namespace LocalLegendre.RunToyako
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

open RunShikotsu (part Prepared budget rating rightBand geometric)
open RunAbashiri (Frame)


def deviation (n a b i : ℕ) := (i:ℝ)*discrepancy n (a/i) (b/i)

theorem distinct (s : P⊆band n F) (q : n^2≤ z) : Set.InjOn (fun i => z/i) P := by
  have l (i j : ℕ) (u : i∈P) (v : j∈P) (t : i< j) : z/j< z/i := by
    have p : 0< i := (Nat.zero_le _).trans_lt (mem_Ioc.mp (s u)).1
    have r := (mem_Ioc.mp (s v)).2
    have y := RunKuttara.divide q p t r (by omega : 1*j≤2*n)
    simpa [RunKuttara.spacing,Nat.succ_eq_add_one] using y
  intro i u j v e
  rcases lt_trichotomy i j with t|t|t
  · exact False.elim (ne_of_lt (l i j u v t) e.symm)
  · exact t
  · exact False.elim (ne_of_lt (l j i v u t) e)

theorem location (q : n^2≤ a) (u : a≤2*n^2) (p : 0< c) (l : 2≤ n)
    (r : part n c i) : c*n/2≤ a/i ∧ a/i≤32*(c*n/2) := by
  have y : 0< i := by by_contra! e;have t := r.1;rw [show i=0 by omega,mul_zero] at t;omega
  have k : c*n≤ a/i := (Nat.le_div_iff_mul_le y).mpr (by
    linarith only [q,Nat.mul_le_mul_left n r.2])
  have h : a/i<4*(c*n) := (Nat.div_lt_iff_lt_mul y).mpr (by
    linarith only [u,Nat.mul_lt_mul_of_pos_right r.1 (by omega : 0< n)])
  have v := Nat.le_mul_of_pos_left n p
  constructor <;> omega

theorem block (g : Prepared n F K D) (q : n^2≤ a) (u : b≤2*n^2)
    (f : Frame n F M a b) (m : 0<M) (v : M≤D)
    (l : 0< c) (r : c≤F) (s : P⊆band n F) (y : ∀i∈P,part n c i) :
    ∑i∈P,(discrepancy n (a/i) (b/i))^2≤8060000000*c*n*D*(log n)^2 := by
  have x : 2≤ n := by
    linarith only [g.room,Nat.le_mul_of_pos_left D g.cut,g.pos]
  have e := rightBand g l r m (v.trans (Nat.le_mul_of_pos_left _ (by have := g.cut;positivity)))
    P _ _ (distinct s q) (distinct s (q.trans f.order)) (fun i j =>
      ⟨(location q (f.order.trans u) l x (y _ j)).1,
        (location q (f.order.trans u) l x (y _ j)).2,
        Nat.div_le_div_right f.order,f.narrow i (s j)⟩)
  have t : (↑(c*n/2:ℕ):ℝ)≤ c*(n:ℝ) := by exact_mod_cast Nat.div_le_self (c*n) 2
  rw [mul_assoc 8060000000]
  exact e.trans (by gcongr)

#print axioms distinct
#print axioms location
#print axioms block
end LocalLegendre.RunToyako
