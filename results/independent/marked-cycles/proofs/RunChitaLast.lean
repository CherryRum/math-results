import RunChitaBarrier
noncomputable section
namespace LocalLegendre.RunChita
open Real Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {x y z : ℝ} {n m k l p q r a b d s j : ℕ}
variable {f g : Test} {S T : List ℕ}


theorem count_cons (j a : ℕ) (S : List ℕ) :
    stat [j] (a::S)=(if a=j then 1 else 0)+stat [j] S := by
  rfl

theorem total (n : ℕ) (h : ∀ j ∈ S,j∈Icc 1 n) :
    (∑ j ∈ Icc 1 n,(j:ℝ)*stat [j] S)=(S.sum:ℝ) := by
  induction S with
  | nil => simp [stat,marks,mark]
  | cons a s ih =>
    rw [List.forall_mem_cons] at h
    simp_rw [count_cons,mul_add,mul_ite,mul_one,mul_zero]
    rw [sum_add_distrib,ih h.2,List.sum_cons,Nat.cast_add]
    simp [h.1]

theorem largest (h : 0<n) (v : valid n S) : stat [n] S=single S := by
  have d (j : ℕ) (s : List ℕ) (g : s.sum<j) : stat [j] s=0 := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      rw [List.sum_cons] at g
      rw [count_cons,ite_eq_right (by omega),ih (by omega),zero_add]
  obtain ⟨a,b⟩ := v
  cases S with
  | nil => simp at b;omega
  | cons p s =>
    rw [List.sum_cons] at b
    rw [List.forall_mem_cons] at a
    rw [count_cons,d _ _ (by omega : s.sum<n),add_zero]
    cases s with
    | nil => simp at b;simp [single,b]
    | cons q t =>
      rw [List.sum_cons] at b
      rw [List.forall_mem_cons] at a
      simp [single,show p≠n by omega]

def recover (n : ℕ) (S : List ℕ) :=
  1-(∑ j ∈ Icc 1 (n-1),(j:ℝ)*stat [j] S)/n

theorem exact (h : 0<n) (v : valid n S) : recover n S=single S := by
  have t : ∀ j∈S,j∈Icc 1 n := fun j i =>
    mem_Icc.mpr ⟨v.1 j i,v.2 ▸ List.single_le_sum (fun a _ => Nat.zero_le a) j i⟩
  have g := total n t
  rw [v.2,← Nat.sub_add_cancel h] at g
  rw [sum_Icc_succ_top (by omega : 1≤n-1+1),Nat.sub_add_cancel h,largest h v] at g
  unfold recover
  field_simp
  linarith

#print axioms count_cons
#print axioms total
#print axioms largest
#print axioms exact
end LocalLegendre.RunChita
