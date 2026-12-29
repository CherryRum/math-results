import RunKuttaraReach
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


theorem compress (p : 0< c) {X : ℝ} (x : 0≤X)
    (t : spacing c*X≤17000000000*(↑(c*n/2:ℕ):ℝ)*(↑(8*c^2*d:ℕ):ℝ)*(log n)^2) :
    X≤1100000000000*c*n*d*(log n)^2 := by
  have r : (↑(c*n/2:ℕ):ℝ)≤ c*(n:ℝ) := by exact_mod_cast Nat.div_le_self (c*n) 2
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ)≤17000000000))
    (Nat.cast_nonneg (α:=ℝ) (8*c^2*d))) (sq_nonneg (log n))
  have b := t.trans k
  push_cast at b
  have m : (c:ℝ)^2≤8*spacing c := by exact_mod_cast (size p).2.2
  apply le_of_mul_le_mul_left _ (by positivity : 0<(c:ℝ)^2)
  linarith only [b,mul_le_mul_of_nonneg_right m x,
    show 0≤(c:ℝ)^3*n*d*(log n)^2 by positivity]

theorem single (p : 0< c) (j : c^2≤ d) (q : n^2≤ z) (u : z≤2*n^2)
    (s : ∀i∈S,Strip n c d i)
    (g : windows n (c*n/2) (32*(c*n/2)) (8*c^2*d) 8060000000) :
    ∑i∈S,(RunSaroma.jump n z d i)^2≤1100000000000*c*n*d*(log n)^2 := by
  obtain ⟨a,b⟩ := gaps q s
  exact compress p (sum_nonneg fun _ _ => sq_nonneg _)
    (RunAkan.saving g a b (many p j) (fun i e => fit (s _ e) q u))

theorem weighted (p : 0< c) (j : c^2≤ d) (q : n^2≤ z) (u : z≤2*n^2)
    (s : ∀i∈S,Strip n c d i)
    (g : windows n (c*n/2) (32*(c*n/2)) (8*c^2*d) 8060000000) :
    c*∑i∈S,((i:ℝ)*RunSaroma.jump n z d i)^2≤1100000000000*(n:ℝ)^3*d*(log n)^2 := by
  have h (i) (r : i∈S) : (c:ℝ)^2*((i:ℝ)*RunSaroma.jump n z d i)^2≤
      (n:ℝ)^2*(RunSaroma.jump n z d i)^2 := by
    rw [←mul_pow,←mul_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (s i r).upper) 2) (sq_nonneg _)
  have v := sum_le_sum h
  rw [←mul_sum,←mul_sum] at v
  apply le_of_mul_le_mul_left _ (by positivity : 0<(c:ℝ))
  linarith only [v,mul_le_mul_of_nonneg_left (single p j q u s g) (sq_nonneg (n:ℝ))]

#print axioms compress
#print axioms single
#print axioms weighted
end LocalLegendre.RunKuttara
