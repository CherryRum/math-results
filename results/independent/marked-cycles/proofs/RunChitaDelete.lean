import RunChitaMark
noncomputable section
namespace LocalLegendre.RunChita
open Real Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {x y z : ℝ} {n m k l p q r a b d s j : ℕ}
variable {f g : Test} {S T : List ℕ}


theorem remove (i : 0<j) (n : ℕ) (f : Test) :
    (j:ℝ)*avg n (mark j f) = if j≤n then avg (n-j) f else 0 := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases h : n=0
    · subst n;simp [avg,mark,show ¬j≤0 by omega]
    have v := Nat.pos_of_ne_zero h
    apply mul_left_cancel₀ (show (n:ℝ)≠0 by positivity)
    rw [mul_left_comm,recursion v,mul_add,mul_sum]
    have t (a : ℕ) (k : a∈Icc 1 n) := ih _ (Nat.sub_lt v (mem_Icc.mp k).1)
      (fun t => f (a::t))
    rw [sum_congr rfl t,shrink]
    simp only [mem_Icc,and_iff_right (show 1≤j from i)]
    by_cases e : j≤n
    · rw [ite_eq_left e,Nat.cast_sub e]
      ring
    rw [ite_eq_right e,show n-j=0 by omega]
    simp

theorem deletion (i : 0<j) (v : j≤n) (f : Test) :
    avg n (mark j f)=avg (n-j) f/j := by
  rw [eq_div_iff (by positivity),mul_comm,remove i,ite_eq_left v]

theorem many (i : ∀ j ∈ S,0<j) (v : S.sum≤n) (f : Test) :
    avg n (marks S f)=avg (n-S.sum) f/(S.prod:ℝ) := by
  induction S generalizing n with
  | nil => simp [marks]
  | cons a s ih =>
    rw [List.forall_mem_cons] at i
    rw [List.sum_cons] at v
    rw [marks,deletion i.1 (by omega : a≤n),ih i.2 (by omega),List.prod_cons,List.sum_cons,
      Nat.sub_sub,Nat.cast_mul,div_div,mul_comm (s.prod:ℝ)]

theorem missing (i : ∀ j ∈ S,0<j) (v : n<S.sum) (f : Test) : avg n (marks S f)=0 := by
  induction S generalizing n with
  | nil => simp at v
  | cons a s ih =>
    rw [List.forall_mem_cons] at i
    rw [List.sum_cons] at v
    rw [marks]
    apply mul_left_cancel₀ (show (a:ℝ)≠0 by have := i.1;positivity)
    rw [remove i.1,mul_zero]
    split
    · exact ih i.2 (by omega)
    rfl

#print axioms remove
#print axioms deletion
#print axioms many
#print axioms missing
end LocalLegendre.RunChita
