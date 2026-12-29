import RunNakakoshikiLight
noncomputable section
namespace LocalLegendre.RunNakakoshiki
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z w : ℕ}
open BlockTrace.HalfHaar.Dilation.SquareTail.Panel (allPrimePairs mem_physical Lattice all_prime_panel_saving)

open RunSatsumaiwojima (row rest heavy layer pair locate good raw unitMass mass pos mono unitLe scaled estimate eventuallyGood)

def cut (n t : ℕ) := (rest n).filter (fun x => x.minFac≤ t)

theorem cover (n t : ℕ) : cut n t⊆light n∪heavy n t := by
  intro x h
  obtain ⟨v,q⟩ := Finset.mem_filter.mp h
  by_cases w : x∈heavy n n
  · obtain ⟨_,l,k,_⟩ := Finset.mem_filter.mp w
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨v,l,k,q⟩))
  exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨v,w⟩))

theorem subadd (P Q : Finset ℕ) : mass (P∪Q)≤ mass P+mass Q := by
  have l : mass (P∪Q)+mass (P∩Q)=mass P+mass Q := Finset.sum_union_inter
  have t := Finset.sum_nonneg (s:=P∩Q) (fun x _ => pos x)
  unfold mass at l ⊢
  linarith only [l,t]

theorem scaledCut (u : 0<δ) :
    ∀ᶠ n in atTop,∀t : ℕ,t≤ n →
    mass (cut n t)*(Real.log n)^2≤δ+15000*t/n := by
  filter_upwards [eventuallyGood,negligible u] with n g d t h
  refine le_trans (mul_le_mul_of_nonneg_right ((mono (cover n t)).trans (subadd _ _))
    (sq_nonneg _)) ?_
  rw [add_mul]
  exact add_le_add d (estimate g h)

theorem full (s : 2≤ n) : cut n n=rest n := by
  ext x
  exact ⟨fun v => (Finset.mem_filter.mp v).1,fun v => Finset.mem_filter.mpr
    ⟨v,(locate v s).2.2.2.1⟩⟩

theorem bound : ∀ᶠ n in atTop,mass (rest n)≤15001/(Real.log n)^2 := by
  filter_upwards [eventually_ge_atTop 2,scaledCut zero_lt_one] with n s h
  have l : 1<(n:ℝ) := by exact_mod_cast s
  have t := h n le_rfl
  rw [full s,mul_div_cancel_right₀ _ (by positivity : (n:ℝ)≠0)] at t
  rw [le_div_iff₀ (sq_pos_of_pos (Real.log_pos l))]
  linarith only [t]

#print axioms cover
#print axioms subadd
#print axioms scaledCut
#print axioms full
#print axioms bound
end LocalLegendre.RunNakakoshiki
