import Mathlib.Tactic
noncomputable section
namespace LocalLegendre.RunChita
open Real Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {x y z : ℝ} {n m k l p q r a b d s j : ℕ}
abbrev Test := List ℕ → ℝ
variable {f g : Test} {S T : List ℕ}


def avg : ℕ → Test → ℝ
  | 0,f => f []
  | n+1,f => (∑ j ∈ Icc 1 (n+1),if 0<j then avg (n+1-j) (fun t => f (j::t)) else 0)/(n+1:ℕ)
termination_by n _ => n
decreasing_by omega

theorem cut (v : 0<n) (f : Test) :
    n*avg n f = ∑ j ∈ Icc 1 n,avg (n-j) (fun t => f (j::t)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [avg,mul_div_cancel₀ _ (by positivity)]
    exact sum_congr rfl fun j i => ite_eq_left (mem_Icc.mp i).1

def valid (n : ℕ) (t : List ℕ) := (∀ j∈t,0<j) ∧ t.sum=n

theorem cons (i : j∈Icc 1 n) (v : valid (n-j) S) : valid n (j::S) := by
  obtain ⟨a,b⟩ := mem_Icc.mp i
  rw [valid,List.sum_cons,v.2,Nat.add_sub_of_le b]
  exact ⟨by simpa only [List.forall_mem_cons] using And.intro (show 0<j from a) v.1,rfl⟩

theorem compare (n : ℕ) (f g : Test) (e : ∀ t,valid n t → f t ≤ g t) :
    avg n f ≤ avg n g := by
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    by_cases h : n=0
    · subst n;rw [avg,avg];exact e [] (by simp [valid])
    have t := Nat.pos_of_ne_zero h
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by positivity)
    rw [cut t,cut t]
    exact sum_le_sum fun j i => ih _ (Nat.sub_lt t (mem_Icc.mp i).1) _ _
      (fun s v => e _ (cons i v))

theorem agree (n : ℕ) (f g : Test) (e : ∀ t,valid n t → f t=g t) :
    avg n f=avg n g :=
  le_antisymm (compare _ _ _ fun t v => (e t v).le) (compare _ _ _ fun t v => (e t v).ge)

#print axioms cut
#print axioms cons
#print axioms compare
#print axioms agree
end LocalLegendre.RunChita
