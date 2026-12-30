import RunHahajimaEven
noncomputable section
namespace LocalLegendre.RunHahajima
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y s z : ℕ} {A : Finset ℕ}


theorem odd_case (l : 4≤ n) (h : family n D A) (p : 1≤D)
    (d : D≤ n) (r : n^2+2*n≤D^3) (u : 0< s) (e : s≤ n^2+2*n)
    (g : s%2=1) (t : s∉primes n) : s∈products A := by
  have m : s<(n+1)^2 := by nlinarith
  obtain ⟨x,y,o,a,b,i,_,v⟩ := ordered p u (e.trans r) m
  have w : y≤ n^2 := by
    by_contra! z
    have f := v.resolve_left (not_le_of_gt ((Nat.pow_le_pow_left d 2).trans_lt z))
    have j : x=1 := by
      by_contra! q
      have k := Nat.mul_le_mul_right y (show 2≤ x by omega)
      nlinarith only [z,k,o,e,show 2*n≤ n^2 by nlinarith]
    rw [j,one_mul] at o
    exact t (mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,m⟩,o.symm ▸ f⟩)
  have y₁ := (Nat.odd_mul.mp (o ▸ Nat.odd_iff.mpr g : Odd (x*y))).2
  exact pair (small l h a (by omega)) (kept h i w y₁ v) o

theorem no_extra (l : 4≤ n) (h : family n D A) (p : 1≤D)
    (d : D≤ n) (r : n^2+2*n≤D^3) : defect A ⊆ primes n := by
  intro s h₀
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h₀
  obtain ⟨⟨x,y⟩,u,e⟩ := mem_image.mp a
  change x+y=s at e
  obtain ⟨i,j⟩ := mem_product.mp u
  have z := inside h i
  have t := inside h j
  change (1≤ x ∧ x≤ n^2) ∧ (x≤2*n ∨ x%2=1) at z
  change (1≤ y ∧ y≤ n^2) ∧ (y≤2*n ∨ y%2=1) at t
  by_cases w : s%2=0
  · exact False.elim (b (even_case l h p (by omega) (by omega) (by omega) w))
  exact of_not_not fun g => b (odd_case l h p d r (by omega) (by omega) (by omega) g)

theorem missing (l : 4≤ n) (h : family n D A) : primes n ⊆ defect A := by
  intro x e
  obtain ⟨u,p⟩ := mem_filter.mp e
  obtain ⟨a,b⟩ := mem_Ioo.mp u
  have z := Nat.odd_iff.mp (p.odd_of_ne_two (by nlinarith))
  have w : x≤ n^2+2*n := by nlinarith
  obtain ⟨_,j,k,t⟩ := top l
  refine Finset.mem_sdiff.mpr ⟨sum_pair (last l h)
    (small l h (x:=x-roof n) (by omega) (by omega)) (by omega),?_⟩
  intro r
  obtain ⟨⟨y,v⟩,o,g⟩ := mem_image.mp r
  change y*v=x at g
  obtain ⟨i,s⟩ := mem_product.mp o
  have f : y≤ n^2 := (inside h i).1.2
  have c : v≤ n^2 := (inside h s).1.2
  have yv : (y*v).Prime := g.symm ▸ p
  obtain (⟨_,rfl⟩|⟨_,rfl⟩) := Nat.prime_mul_iff.mp yv
  · rw [mul_one] at g;omega
  rw [one_mul] at g;omega

#print axioms odd_case
#print axioms no_extra
#print axioms missing
end LocalLegendre.RunHahajima
