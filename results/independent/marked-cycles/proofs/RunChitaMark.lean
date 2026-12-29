import RunChitaLinear
noncomputable section
namespace LocalLegendre.RunChita
open Real Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {x y z : ℝ} {n m k l p q r a b d s j : ℕ}
variable {f g : Test} {S T : List ℕ}


def mark (j : ℕ) (f : Test) : Test
  | [] => 0
  | a::t => (if a=j then f t else 0)+mark j (fun l => f (a::l)) t

def marks : List ℕ → Test → Test
  | [], f => f
  | j::s, f => mark j (marks s f)

theorem head (j a n : ℕ) (f : Test) :
    avg n (fun t => mark j f (a::t))=
      (if a=j then avg n f else 0)+avg n (mark j (fun t => f (a::t))) := by
  simp only [mark]
  rw [add]
  by_cases e : a=j <;> simp only [e,ite_true,ite_false,constant]

theorem start (n j : ℕ) (f : Test) :
    (∑ a ∈ Icc 1 n, if a=j then avg (n-a) f else 0) =
      if j∈Icc 1 n then avg (n-j) f else 0 := by
  simp

theorem recursion (v : 0<n) (j : ℕ) (f : Test) :
    n*avg n (mark j f)=(if j∈Icc 1 n then avg (n-j) f else 0)+
      ∑ a ∈ Icc 1 n,avg (n-a) (mark j (fun t => f (a::t))) := by
  rw [cut v]
  simp_rw [head]
  rw [sum_add_distrib,start]

theorem shrink (j n : ℕ) (f : Test) :
    (∑ a ∈ Icc 1 n,if j≤n-a then avg (n-a-j) (fun t => f (a::t)) else 0) =
      ((n-j:ℕ):ℝ)*avg (n-j) f := by
  by_cases y : j=0
  · subst j
    by_cases h : n=0
    · simp [h]
    simpa using (cut (Nat.pos_of_ne_zero h) f).symm
  have k : (Icc 1 n).filter (fun a => j≤n-a)=Icc 1 (n-j) := by
    ext a
    rw [mem_filter,mem_Icc,mem_Icc]
    omega
  rw [← sum_filter,k]
  by_cases h : n-j=0
  · simp [h]
  rw [cut (Nat.pos_of_ne_zero h)]
  exact sum_congr rfl fun a _ => by rw [Nat.sub_right_comm]

#print axioms head
#print axioms start
#print axioms recursion
#print axioms shrink
end LocalLegendre.RunChita
