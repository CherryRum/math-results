import RunChitaTwist
noncomputable section
namespace LocalLegendre.RunChita
open Real Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {x y z : ℝ} {n m k l p q r a b d s j : ℕ}
variable {f g : Test} {S T : List ℕ}


def wave (x y : ℝ) (j : ℕ) := x^j-y^j

theorem telescope (x y : ℝ) (n : ℕ) :
    (∑ j ∈ Icc 1 n,wave x y j*((x-y)*x^(n-j)))+
      wave x y (n+1)=((n+1:ℕ):ℝ)*((x-y)*x^n) := by
  by_cases h : n=0
  · simp [h,wave]
  let f := fun j : ℕ => y^j*x^(n+1-j)
  have b (j : ℕ) (i : j∈Icc 1 n) :
      wave x y j*((x-y)*x^(n-j))=(x-y)*x^n+(f (j+1)-f j) := by
    have a := (mem_Icc.mp i).2
    have t : x^j*x^(n-j)=x^n := by rw [← pow_add,Nat.add_sub_of_le a]
    unfold wave f
    rw [show n+1-(j+1)=n-j by omega,show n+1-j=n-j+1 by omega,pow_succ,pow_succ]
    linear_combination (x-y)*t
  rw [sum_congr rfl b,sum_add_distrib,sum_const,nsmul_eq_mul,
    sum_Icc_sub (by omega : 1≤n) f]
  simp only [f,tsub_self,pow_zero,mul_one,Nat.add_sub_cancel,Nat.card_Icc,
    Nat.cast_add,Nat.cast_one,wave,pow_succ]
  ring

theorem geometric (x y : ℝ) (n : ℕ) :
    avg (n+1) (product (wave x y))=(x-y)*x^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply mul_left_cancel₀ (show (↑(n+1:ℕ):ℝ)≠0 by positivity)
    rw [flow _ (by omega : 0<n+1),sum_Icc_succ_top (by omega : 1≤n+1),Nat.sub_self,
      avg,show product (wave x y) []=1 by simp [product],mul_one,← telescope]
    refine congrArg (·+wave x y (n+1)) (sum_congr rfl fun j i => ?_)
    obtain ⟨a,b⟩ := mem_Icc.mp i
    rw [show n+1-j=n-j+1 by omega,ih _ (by omega)]

theorem formula (x y : ℝ) (v : 0<n) :
    avg n (product (wave x y))=(x-y)*x^(n-1) := by
  cases n with
  | zero => omega
  | succ n => simpa using geometric x y n

#print axioms telescope
#print axioms geometric
#print axioms formula
end LocalLegendre.RunChita
