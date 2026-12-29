import RunChitaDelete
noncomputable section
namespace LocalLegendre.RunChita
open Real Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {x y z : ℝ} {n m k l p q r a b d s j : ℕ}
variable {f g : Test} {S T : List ℕ}


def product (c : ℕ → ℝ) (S : List ℕ) := (S.map c).prod
def tilt (c : ℕ → ℝ) (n : ℕ) (f : Test) := avg n (fun t => product c t*f t)

theorem factor (c : ℕ → ℝ) (j : ℕ) (x : ℝ) (f : Test) (S : List ℕ) :
    mark j (fun t => x*c j*product c t*f t) S=x*product c S*mark j f S := by
  induction S generalizing x f with
  | nil => simp [mark]
  | cons a s ih =>
    rw [mark,mark,show product c (a::s)=c a*product c s by simp [product]]
    have e : (fun t => x*c j*product c (a::t)*f (a::t))=
        fun t => x*c a*c j*product c t*f (a::t) := by
      funext t
      simp only [product,List.map_cons,List.prod_cons]
      ring
    rw [e,ih (x*c a) (fun t => f (a::t))]
    split
    · rename_i g
      rw [g]
      ring
    ring

theorem weighted (c : ℕ → ℝ) (i : 0<j) (v : j≤n) (f : Test) :
    tilt c n (mark j f)=c j*tilt c (n-j) f/j := by
  have e : (fun t => product c t*mark j f t) = mark j (fun t => c j*(product c t*f t)) := by
    funext t
    simpa only [one_mul,mul_assoc] using (factor c j 1 f t).symm
  rw [tilt,e,deletion i v,times,tilt]

theorem weighted_many (c : ℕ → ℝ) (i : ∀ j ∈ S,0<j) (v : S.sum≤n) (f : Test) :
    tilt c n (marks S f)=product c S*tilt c (n-S.sum) f/(S.prod:ℝ) := by
  induction S generalizing n with
  | nil => simp [marks,product]
  | cons a s ih =>
    rw [List.forall_mem_cons] at i
    rw [List.sum_cons] at v
    rw [marks,weighted c i.1 (by omega : a≤n),ih i.2 (by omega),List.prod_cons,List.sum_cons,
      Nat.sub_sub,Nat.cast_mul,show product c (a::s)=c a*product c s by simp [product]]
    ring

theorem flow (c : ℕ → ℝ) (v : 0<n) :
    n*avg n (product c) = ∑ j ∈ Icc 1 n,c j*avg (n-j) (product c) := by
  rw [cut v]
  refine sum_congr rfl fun j _ => ?_
  rw [← times]
  simp [product]

#print axioms factor
#print axioms weighted
#print axioms weighted_many
#print axioms flow
end LocalLegendre.RunChita
