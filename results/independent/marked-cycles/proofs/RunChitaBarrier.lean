import RunChitaObserve
noncomputable section
namespace LocalLegendre.RunChita
open Real Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {x y z : ℝ} {n m k l p q r a b d s j : ℕ}
variable {f g : Test} {S T : List ℕ}


def localTest (n : ℕ) (S : List ℕ) := (∀ j∈S,0<j) ∧ S.sum+2≤n

def derived (n : ℕ) (f : Test) := ∃ (T : Finset (List ℕ)) (c : List ℕ → ℝ),
  (∀ S∈T,localTest n S) ∧ ∀ t,valid n t → f t=∑ S ∈ T,c S*stat S t

theorem distribute (n : ℕ) (T : Finset (List ℕ)) (c : List ℕ → ℝ) :
    avg n (fun t => ∑ S∈T,c S*stat S t)=∑ S∈T,c S*avg n (stat S) := by
  induction T using Finset.induction_on with
  | empty => simp [constant]
  | insert j s i ih =>
    simp only [sum_insert i]
    rw [add,times,ih]

theorem transfer (n : ℕ) (T : Finset (List ℕ)) (c : List ℕ → ℝ) (x : ℝ) :
    bias x n (fun t => ∑ S∈T,c S*stat S t)=∑ S∈T,c S*bias x n (stat S) := by
  induction T using Finset.induction_on with
  | empty => simp [bias,constant]
  | insert j s i ih =>
    simp only [sum_insert i]
    unfold bias at ih ⊢
    simp only [mul_add,mul_left_comm (1+x*phase _) (c j)]
    rw [add,times,ih]

theorem invisible (e : derived n f) (x : ℝ) : bias x n f=avg n f := by
  obtain ⟨T,c,i,r⟩ := e
  have t : bias x n f=bias x n (fun s => ∑ S∈T,c S*stat S s) :=
    agree _ _ _ fun s v => by rw [r s v]
  rw [t,transfer,agree _ _ _ r,distribute]
  refine sum_congr rfl fun S j => ?_
  obtain ⟨u,l⟩ := i S j
  rw [blind u l,stat,many u (by omega : S.sum≤n),constant]

theorem barrier (h : 2≤n) (e : derived n f) :
    1/(n:ℝ) ≤ avg n (fun t => |single t-f t|) := by
  have b (x : ℝ) : bias x n (fun t => single t-f t)=(1-x)/n-avg n f := by
    rw [← invisible e x,← one (by omega : 0<n) x]
    unfold bias
    simp only [sub_eq_add_neg,mul_add,mul_neg]
    rw [add,sign]
  let r := fun t => single t-f t
  have a : tilt neg n r= -(1/(n:ℝ)) := by
    have j : bias 1 n r = _ := b 1
    have k : bias (-1) n r = _ := b (-1)
    rw [decompose] at j k
    linear_combination (j-k)/2
  have k : avg n (fun t => - (phase t*r t)) = 1/(n:ℝ) := by
    rw [sign,show avg n (fun t => phase t*r t)=tilt neg n r from rfl,a,neg_neg]
  rw [← k]
  refine compare _ _ _ fun t _ => ?_
  exact (neg_le_abs _).trans_eq (by rw [abs_mul,abs_phase,one_mul])

theorem optimal (h : 2≤n) :
    avg n (fun t => |single t-(0:ℝ)|)=1/(n:ℝ) := by
  have v : ∀ t,|single t-(0:ℝ)|=single t := fun t => by
    rw [sub_zero,abs_of_nonneg]
    unfold single
    split <;> norm_num
  rw [agree n _ single (fun t _ => v t)]
  simpa only [bias,zero_mul,add_zero,one_mul,sub_zero] using one (by omega : 0<n) 0

#print axioms distribute
#print axioms transfer
#print axioms invisible
#print axioms barrier
#print axioms optimal
end LocalLegendre.RunChita
