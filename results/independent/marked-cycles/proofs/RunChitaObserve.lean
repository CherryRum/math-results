import RunChitaParity
noncomputable section
namespace LocalLegendre.RunChita
open Real Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {x y z : ℝ} {n m k l p q r a b d s j : ℕ}
variable {f g : Test} {S T : List ℕ}


def stat (S : List ℕ) := marks S (fun _ => 1)
def single (t : List ℕ) : ℝ := if t.length=1 then 1 else 0

theorem rest (i : ∀ j∈S,0<j) (v : S.sum≤n) (x : ℝ) :
    bias x n (stat S)=(1+x*phase S*avg (n-S.sum) phase)/(S.prod:ℝ) := by
  rw [stat,decompose,many i v,weighted_many neg i v,constant,tilt]
  unfold phase
  simp only [mul_one]
  ring

theorem blind (i : ∀ j∈S,0<j) (v : S.sum+2≤n) (x : ℝ) :
    bias x n (stat S)=1/(S.prod:ℝ) := by
  rw [rest i (by omega),phase_sum (by omega : 2≤n-S.sum),mul_zero,add_zero]

theorem edge (i : ∀ j∈S,0<j) (v : S.sum+1=n) (x : ℝ) :
    bias x n (stat S)=(1-x*phase S)/(S.prod:ℝ) := by
  have e : avg 1 phase= -1 := by
    rw [avg]
    simp [phase,product,neg,avg]
  rw [rest i (by omega),show n-S.sum=1 by omega,e]
  ring

theorem nil_prob (n : ℕ) : avg n (fun t => if t.length=0 then 1 else 0)=if n=0 then 1 else 0 := by
  by_cases h : n=0
  · simp [h,avg]
  rw [ite_eq_right h]
  refine Eq.trans ?_ (constant n 0)
  refine agree _ _ _ fun t v => ite_eq_right ?_
  intro e
  have w := List.length_eq_zero_iff.mp e
  exact h (by simpa [w] using v.2.symm)

theorem one (v : 0<n) (x : ℝ) : bias x n single=(1-x)/n := by
  have f (a : ℕ) : (fun t => (1+x*phase (a::t))*single (a::t)) =
      fun t => (1-x)*(if t.length=0 then (1:ℝ) else 0) := by
    funext t
    simp only [single,length,List.length_cons,Nat.succ_inj]
    by_cases b : t.length=0
    · simp [b,sub_eq_add_neg]
    simp [b]
  rw [bias,eq_div_iff (by positivity),mul_comm,cut v]
  simp_rw [f,times,nil_prob]
  rw [sum_eq_single_of_mem n (mem_Icc.mpr ⟨v,le_rfl⟩)]
  · simp
  intro a i t
  have y := (mem_Icc.mp i).2
  simp [show n-a≠0 by omega]

#print axioms rest
#print axioms blind
#print axioms edge
#print axioms nil_prob
#print axioms one
end LocalLegendre.RunChita
