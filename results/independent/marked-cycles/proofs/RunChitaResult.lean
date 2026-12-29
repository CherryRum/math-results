import RunChitaLast
noncomputable section
namespace LocalLegendre.RunChita
open Real Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {x y z : ℝ} {n m k l p q r a b d s j : ℕ}
variable {f g : Test} {S T : List ℕ}


theorem local_data (h : 2≤n) (b : |x|≤1) :
    bias x n (fun _ => 1)=1 ∧
    (∀ f : Test,(∀ t,valid n t → 0≤f t) → 0≤bias x n f) ∧
    (∀ S,localTest n S → bias x n (stat S)=1/(S.prod:ℝ)) ∧
    (∀ f,derived n f → bias x n f=avg n f) ∧
    bias x n single=(1-x)/n ∧
    bias x n (stat [n-1])=(1+x)/((n:ℝ)-1) ∧
    ∀ y : ℝ,bias x n (product (wave 1 y))=(1-y)*(1-x*y^(n-1)) := by
  have v : 0<n := by omega
  refine ⟨unit h x,fun _ i => nonneg b _ i,fun _ i => blind i.1 i.2 x,fun _ i => invisible i x,
    one v x,?_,fun y => by rw [transform v,one_pow]⟩
  rw [edge (by simp;omega : ∀ j∈[n-1],0<j) (by simp;omega : [n-1].sum+1=n)]
  simp [length,Nat.cast_sub (show 1≤n by omega)]

theorem contrast (h : 2≤n) :
    (∀ f,derived n f → bias 1 n f = bias (-1) n f) ∧
    bias 1 n single=0 ∧ bias (-1) n single=2/n ∧
    bias (-1) n (stat [n-1])=0 ∧ bias 1 n (stat [n-1])=2/((n:ℝ)-1) := by
  have a := local_data h (by norm_num : |(1:ℝ)|≤1)
  have b := local_data h (by norm_num : |(-1:ℝ)|≤1)
  refine ⟨fun f i => (a.2.2.2.1 f i).trans (b.2.2.2.1 f i).symm,?_⟩
  rw [a.2.2.2.2.1,b.2.2.2.2.1,a.2.2.2.2.2.1,b.2.2.2.2.2.1]
  norm_num

theorem threshold (h : 2≤n) :
    (∀ f,derived n f → 1/(n:ℝ)≤avg n (fun t => |single t-f t|)) ∧
    (avg n (fun t => |single t-(0:ℝ)|)=1/(n:ℝ)) ∧
    ∀ t,valid n t → recover n t=single t := by
  exact ⟨fun _ e => barrier h e,optimal h,fun _ v => exact (by omega) v⟩

#print axioms local_data
#print axioms contrast
#print axioms threshold
end LocalLegendre.RunChita
