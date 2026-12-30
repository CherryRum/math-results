import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
noncomputable section
namespace LocalLegendre.RunHahajima
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y s z : ℕ} {A : Finset ℕ}


def basic (D x : ℕ) := x ≤ D^2 ∨ x.Prime

theorem cofactor (h : D≤ a) (p : 0<D) (t : a*b≤D^3) : b≤D^2 := by
  apply le_of_mul_le_mul_left _ p
  rw [←pow_succ']
  exact (Nat.mul_le_mul_right _ h).trans t

theorem basis (p : 1≤D) (h : s≤D^3) :
    ∃a b : ℕ,s=a*b ∧ basic D a ∧ basic D b := by
  let R := (Icc 1 D).filter fun v => v∣s
  have z : R.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,p⟩,one_dvd _⟩⟩
  let a := R.max' z
  have g : a∈R := max'_mem _ z
  obtain ⟨x,b,e⟩ := mem_filter.mp g
  obtain ⟨l,r⟩ := mem_Icc.mp x
  by_cases q : b=1
  · refine ⟨a,b,e,Or.inl ?_,Or.inl ?_⟩
    · exact r.trans (by nlinarith)
    rw [q];exact Nat.one_le_pow _ _ p
  obtain ⟨t,y,c,o⟩ := Nat.exists_prime_and_dvd q
  have v : s=a*t*c := by rw [e,o,mul_assoc]
  by_cases w : D≤ t
  · have m : s=t*(a*c) := by rw [v];ring
    exact ⟨t,a*c,m,Or.inr y,Or.inl (cofactor w p (m ▸ h))⟩
  have i : D≤ a*t := by
    by_contra! f
    have m : a*t∈R := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos l y.pos,f.le⟩,⟨c,v⟩⟩
    have k : a*t ≤ a := le_max' _ _ m
    nlinarith [y.two_le]
  refine ⟨a*t,c,v,Or.inl ?_,Or.inl (cofactor i p (v ▸ h))⟩
  rw [sq]
  exact Nat.mul_le_mul r (by omega)

theorem ordered (p : 1≤D) (u : 0< s) (h : s≤D^3) (v : s<(n+1)^2) :
    ∃a b : ℕ,s=a*b ∧ 1≤ a ∧ a≤ n ∧ 1≤ b ∧ basic D a ∧ basic D b := by
  obtain ⟨x,y,e,hx,hy⟩ := basis p h
  have l : 1≤ x := Nat.pos_of_ne_zero (by rintro rfl; simp [e] at u)
  have r : 1≤ y := Nat.pos_of_ne_zero (by rintro rfl; simp [e] at u)
  by_cases t : x≤ n
  · exact ⟨x,y,e,l,t,r,hx,hy⟩
  have w : y≤ n := by
    by_contra! b
    have g := Nat.mul_le_mul (show n+1≤ x by omega) (show n+1≤ y by omega)
    rw [←sq,←e] at g
    omega
  exact ⟨y,x,e.trans (mul_comm _ _),r,w,l,hy,hx⟩

#print axioms cofactor
#print axioms basis
#print axioms ordered
end LocalLegendre.RunHahajima
