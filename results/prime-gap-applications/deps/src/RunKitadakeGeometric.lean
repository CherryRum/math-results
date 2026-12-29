import RunHodakaResult
noncomputable section
namespace LocalLegendre.RunKitadake
open Finset Real Filter MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {N k j i n : ℕ} {a b r A B x y z u v h C D M : ℝ}
variable {φ ψ f g : ℝ → ℝ} {S : Finset ℕ} {p w : ℕ → ℝ}

open RunKaze
variable {F : ℕ → ℝ → ℝ} {H R : ℕ → ℝ}

open RunHodaka (Edges)
variable {J : Finset ℕ} {L : ℕ → ℕ → ℝ} {U V Y Z : ℕ → ℝ}


theorem layers (p : ∀j≤ k,∑n∈J,(L j n)^2≤Y j) (d : ∀j< k,Y j=2*Y (j+1)) :
    ∑n∈J,(∑i∈range (k+1),L i n)^2≤12*Y 0 := by
  induction k generalizing Y L with
  | zero =>
    have h := p 0 le_rfl
    simp only [Nat.zero_add,range_one,sum_singleton]
    linarith only [h,sum_nonneg (s:=J) (fun i _ => sq_nonneg (L 0 i))]
  | succ k ih =>
    let v (n : ℕ) := ∑j∈range (k+1),L (j+1) n
    have u : ∑n∈J,(v n)^2≤12*Y 1 :=
      ih (Y:=fun i => Y (i+1)) (L:=fun i => L (i+1))
        (fun j h => p (j+1) (by omega)) (fun j h => d (j+1) (by omega))
    have s (n : ℕ) :
        (∑i∈range (k+1+1),L i n)^2≤4*(L 0 n)^2+4/3*(v n)^2 := by
      rw [sum_range_succ']
      change (v n+L 0 n)^2≤_
      linarith only [sq_nonneg (3*L 0 n-v n)]
    have r := sum_le_sum (s:=J) fun i _ => s i
    rw [sum_add_distrib,←mul_sum,←mul_sum] at r
    linarith only [r,p 0 (by omega),u,d 0 (by omega)]

theorem total (m : ∀n∈J,|Z n|≤5*∑i∈range (k+1),L i n)
    (p : ∀j≤ k,∑n∈J,(L j n)^2≤Y j) (d : ∀j< k,Y j=2*Y (j+1)) :
    ∑n∈J,(Z n)^2≤300*Y 0 := by
  have s (i) (h : i∈J) := pow_le_pow_left₀ (abs_nonneg _) (m i h) 2
  have y := sum_le_sum s
  simp only [sq_abs,mul_pow,←mul_sum] at y
  linarith only [y,layers p d]

#print axioms layers
#print axioms total
end LocalLegendre.RunKitadake
