import RunChitaCut
noncomputable section
namespace LocalLegendre.RunChita
open Real Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {x y z : ℝ} {n m k l p q r a b d s j : ℕ}
variable {f g : Test} {S T : List ℕ}


theorem constant (n : ℕ) (x : ℝ) : avg n (fun _ => x)=x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases e : n=0
    · rw [e,avg]
    have v := Nat.pos_of_ne_zero e
    apply mul_left_cancel₀ (show (n:ℝ)≠0 by positivity)
    rw [cut v,sum_congr rfl (fun j i => ih _ (Nat.sub_lt v (mem_Icc.mp i).1))]
    simp

theorem positive (n : ℕ) (f : Test) (i : ∀ t,valid n t → 0≤f t) : 0≤avg n f :=
  (constant n 0).symm.trans_le (compare _ _ _ i)

theorem affine (n : ℕ) (f g : Test) (x y : ℝ) :
    avg n (fun t => x*f t+y*g t)=x*avg n f+y*avg n g := by
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    by_cases e : n=0
    · simp [e,avg]
    have v := Nat.pos_of_ne_zero e
    apply mul_left_cancel₀ (show (n:ℝ)≠0 by positivity)
    rw [cut v,mul_add,mul_left_comm _ x,mul_left_comm _ y,cut v,cut v,
      mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j i => ih _ (Nat.sub_lt v (mem_Icc.mp i).1)
      (fun t => f (j::t)) (fun t => g (j::t))

theorem add (n : ℕ) (f g : Test) :
    avg n (fun t => f t+g t)=avg n f+avg n g := by simpa using affine n f g 1 1

theorem times (n : ℕ) (f : Test) (x : ℝ) :
    avg n (fun t => x*f t)=x*avg n f := by simpa using affine n f f x 0

theorem sign (n : ℕ) (f : Test) : avg n (fun t => -f t)= -avg n f := by
  simpa using times n f (-1)

#print axioms constant
#print axioms positive
#print axioms affine
#print axioms add
#print axioms times
#print axioms sign
end LocalLegendre.RunChita
