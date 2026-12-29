import RunNoriBudget

/-! Choose reference radius j/X. Only radii exceeding α j/X need to pay. -/
noncomputable section
namespace LocalLegendre.RunNori
open Finset Filter MeasureTheory PrimeGaps
open scoped Topology Classical ContDiff ComplexConjugate Real ArithmeticFunction
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {m : ℝ → ℂ} {T D E c h : ℝ} {S : Finset ℕ} {b x : ℕ → ℝ}
open PrimeGaps.PositiveSide
variable {k : ℝ → ℂ}
open Wings Real
variable {r n H M N : ℕ} {δ ε : ℝ}
variable {B : ℝ}
variable {G : ℝ} {s : ℕ}
open RunClove RunThyme
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}
variable (F : ℕ → ContDiffBump (0:ℝ))
variable {L w : ℕ → ℝ}
variable {len : ℕ → ℕ}
variable {C : ℝ}
open RunTulsi
variable {P Q X i j : ℕ} {q : ℕ → ℕ} {A R Y : ℝ}
variable {α ξ : ℝ} {J : ℕ}

def tick (X j : ℕ) := (X:ℝ)/j
def rate (X j i : ℕ) (q : ℕ → ℕ) := (rad i (q i) - (j:ℝ)/X)⁻¹
def tax (B C : ℝ) (X j : ℕ) := B*log (tick X j)+C
def due (X j : ℕ) (α : ℝ) (P Q : ℕ) :=
  4/X * weight P Q^2 * max (rad P Q-α*(j/X)) 0

theorem chosen (a : 1 < α) (v : 0 < j) (w : j ≤ X)
    (k : rad i (q i) ≤ 1) (y : α*((j:ℝ)/X) ≤ rad i (q i)) :
    1 ≤ rate X j i q ∧ rate X j i q ≤ (1+1/(α-1))*tick X j ∧
      1/rate X j i q + 1/tick X j = rad i (q i) := by
  have p : 0 < (j:ℝ) := by exact_mod_cast v
  have u : 0 < (X:ℝ) := by exact_mod_cast v.trans_le w
  have t := sub_pos.mpr a
  have h := div_pos p u
  have g : (α-1)*(j/X) ≤ rad i (q i) - (j:ℝ)/X := by linarith
  have m := (mul_pos t h).trans_le g
  unfold rate tick
  refine ⟨?_,?_,?_⟩
  · rw [← one_div,le_div_iff₀ m,one_mul]
    linarith
  · rw [← one_div]
    refine (one_div_le_one_div_of_le (mul_pos t h) g).trans ?_
    rw [div_mul_eq_div_div,div_div_eq_mul_div]
    field_simp
    linarith
  rw [one_div,inv_inv,one_div,inv_div,sub_add_cancel]

theorem charge (a : 1 < α) (v : 0 < j) (w : j ≤ X)
    (y : α*((j:ℝ)/X) ≤ rad i (q i)) :
    due X j α i (q i) ≤ (j:ℝ)⁻¹ * (4/tick X j * (weight i (q i)^2/rate X j i q)) := by
  have p : 0 < (j:ℝ) := by exact_mod_cast v
  have u : 0 < (X:ℝ) := by exact_mod_cast v.trans_le w
  have h := div_pos p u
  rw [due,max_eq_left (sub_nonneg.mpr y),tick,rate,div_inv_eq_mul]
  calc
    _ ≤ 4/(X:ℝ)*weight i (q i)^2 * (rad i (q i) - j/X) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_lt_mul_of_pos_right a h]
    _ = _ := by field_simp

theorem summed (hr : RealWeil) (g : 0 < G) (a : 1 < α) (b : 1 < B) (y : B ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (q : ℕ → ℕ), shell X G q S →
      ∀ j : ℕ, 0 < j → j ≤ X →
        (∑ i ∈ S, due X j α i (q i)) ≤ (j:ℝ)⁻¹ * tax B C X j^2 := by
  obtain ⟨C,h,m⟩ := budget hr g (by have := sub_pos.mpr a;exact le_add_of_nonneg_right (by positivity) : 1 ≤ 1+1/(α-1)) b y
  refine ⟨C,h,?_⟩
  filter_upwards [m] with X k S q f j v w
  let E := S.filter (fun i => α*((j:ℝ)/X) ≤ rad i (q i))
  have sub : E ⊆ S := filter_subset _ _
  have u : shell X G q E := ⟨fun i l => f.1 i (sub l),fun i l n r => f.2 i (sub l) n (sub r)⟩
  have c : 1 ≤ tick X j := (one_le_div (by exact_mod_cast v :
    0 < (j:ℝ))).mpr (Nat.cast_le.mpr w)
  have d (i) (l : i ∈ E) := chosen a v w (near (u.1 i l).1 (u.1 i l).2.1).2.1 (mem_filter.mp l).2
  have p := mul_le_mul_of_nonneg_left (k E q _ _ u c d)
    (inv_nonneg.mpr (Nat.cast_nonneg j : (0:ℝ) ≤ j))
  rw [mul_sum,mul_sum] at p
  refine le_trans ?_ p
  rw [← sum_subset sub (f:=fun i => due X j α i (q i)) (by
    intro i l n
    have t : ¬ α*((j:ℝ)/X) ≤ rad i (q i) := fun s => n (mem_filter.mpr ⟨l,s⟩)
    rw [due,max_eq_right (sub_nonpos.mpr (lt_of_not_ge t).le),mul_zero])]
  exact sum_le_sum fun i l => charge a v w (mem_filter.mp l).2

#print axioms chosen
#print axioms charge
#print axioms summed
end LocalLegendre.RunNori
