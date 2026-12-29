import RunChitaGeometric
noncomputable section
namespace LocalLegendre.RunChita
open Real Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {x y z : ℝ} {n m k l p q r a b d s j : ℕ}
variable {f g : Test} {S T : List ℕ}


def neg : ℕ → ℝ := fun _ => -1
def phase (S : List ℕ) := product neg S
def bias (x : ℝ) (n : ℕ) (f : Test) := avg n (fun t => (1+x*phase t)*f t)

theorem length (S : List ℕ) : phase S=(-1:ℝ)^S.length := by
  induction S with
  | nil => simp [phase,product]
  | cons a s ih =>
    rw [show phase (a::s)= -phase s by simp [phase,neg,product],ih,List.length_cons,pow_succ]
    ring

theorem abs_phase (S : List ℕ) : |phase S|=1 := by rw [length,abs_pow];simp

theorem phase_sum (h : 2≤n) : avg n phase=0 := by
  have t (s : List ℕ) (i : valid n s) : phase s=product (wave 0 1) s := by
    unfold phase product
    congr 1
    exact List.map_congr_left fun j e => by
      rw [neg,wave,zero_pow (i.1 j e).ne',one_pow,zero_sub]
  rw [agree n _ _ t,formula _ _ (by omega : 0<n),zero_pow (by omega : n-1≠0),mul_zero]

theorem decompose (x : ℝ) (n : ℕ) (f : Test) :
    bias x n f = avg n f+x*tilt neg n f := by
  rw [bias,tilt,← times,← add]
  exact agree _ _ _ fun t _ => by unfold phase;ring

theorem unit (h : 2≤n) (x : ℝ) : bias x n (fun _ => 1)=1 := by
  rw [decompose,constant,tilt]
  simp only [mul_one,show product neg=phase from rfl,phase_sum h,mul_zero,add_zero]

theorem nonneg (b : |x|≤1) (n : ℕ) (i : ∀ t,valid n t → 0≤f t) : 0≤bias x n f := by
  refine positive n _ (fun t v => mul_nonneg ?_ (i _ v))
  have h : |x*phase t|≤1 := by rw [abs_mul,abs_phase,mul_one];exact b
  linarith [(abs_le.mp h).1]

theorem swap (x y : ℝ) (S : List ℕ) :
    phase S*product (wave x y) S = product (wave y x) S := by
  induction S with
  | nil => simp [phase,product]
  | cons a s ih =>
    unfold phase product at *
    simp only [List.map_cons,List.prod_cons,neg] at *
    simp only [wave] at *
    linear_combination (y^a-x^a)*ih

theorem transform (v : 0<n) (z x y : ℝ) :
    bias z n (product (wave x y))=(x-y)*(x^(n-1)-z*y^(n-1)) := by
  have e : tilt neg n (product (wave x y)) = avg n (product (wave y x)) :=
    agree _ _ _ (fun t _ => swap x y t)
  rw [decompose,e,formula _ _ v,formula _ _ v]
  ring

#print axioms length
#print axioms abs_phase
#print axioms phase_sum
#print axioms decompose
#print axioms unit
#print axioms nonneg
#print axioms swap
#print axioms transform
end LocalLegendre.RunChita
