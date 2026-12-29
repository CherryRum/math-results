import RunAsahidakeLeaf
noncomputable section
namespace LocalLegendre.RunAsahidake
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y r₁ r₂ c : ℝ}
open MeasureTheory

variable {A D₁ U₁ w : ℝ} {f : ℝ → ℝ}

variable (g : Grid)

theorem pieces (v : g.step≤δ) (k : ℕ) :
    ∀x y : ℝ,(mid g x y).card≤ k → x≤ y → ContinuousOn f (Set.Icc x y) →
      AntitoneOn f (Set.Icc x y) → (∀z∈Set.Icc x y,|err g z|≤δ) →
      |rem g f x y|≤2*δ*(f x-f y) := by
  induction k with
  | zero =>
    intro x y c l h b a
    exact leaf g l h b v a (Finset.card_eq_zero.mp (by omega))
  | succ k ih =>
    intro x y c l h b a
    by_cases u : (mid g x y).Nonempty
    · obtain ⟨i,t⟩ := u
      obtain ⟨_,r,s⟩ := inside g t
      obtain ⟨m,n⟩ := shrink g t
      have e := Finset.card_lt_card m
      have d := Finset.card_lt_card n
      have j := Set.Icc_subset_Icc (le_refl x) s.le
      have w := Set.Icc_subset_Icc r.le (le_refl y)
      have z := ih x (g.atPoint i) (by omega) r.le (h.mono j) (b.mono j)
        (fun _ p => a _ (j p))
      have p := ih (g.atPoint i) y (by omega) s.le (h.mono w) (b.mono w)
        (fun _ q => a _ (w q))
      rw [←combine g r.le s.le (integrable h le_rfl r.le s.le) (integrable h r.le s.le le_rfl)]
      exact (abs_add_le _ _).trans ((add_le_add z p).trans_eq (by ring))
    exact leaf g l h b v a (Finset.not_nonempty_iff_eq_empty.mp u)

theorem approximation (l : x≤ y) (h : ContinuousOn f (Set.Icc x y))
    (b : AntitoneOn f (Set.Icc x y)) (m : 0≤ f y) (v : g.step≤δ)
    (a : ∀z∈Set.Icc x y,|err g z|≤δ) :
    |total g f x y-(∫z in x..y,f z)|≤3*δ*f x := by
  have e := pieces (f:=f) g v _ x y le_rfl l h b a
  have d := b (Set.left_mem_Icc.mpr l) (Set.right_mem_Icc.mpr l) l
  have i := abs_le.mp (a x (Set.left_mem_Icc.mpr l))
  have j := abs_le.mp (a y (Set.right_mem_Icc.mpr l))
  unfold rem at e
  rw [abs_le] at e ⊢
  have p := mul_nonneg (g.pos.trans v) m
  constructor <;> linarith only [e.1,e.2,p,mul_le_mul_of_nonneg_left i.1 (m.trans d),
    mul_le_mul_of_nonneg_left i.2 (m.trans d),mul_le_mul_of_nonneg_left j.1 m,
    mul_le_mul_of_nonneg_left j.2 m]

#print axioms pieces
#print axioms approximation
end LocalLegendre.RunAsahidake
