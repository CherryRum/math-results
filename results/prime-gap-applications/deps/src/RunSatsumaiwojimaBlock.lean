import RunSatsumaiwojimaFactor
noncomputable section
namespace LocalLegendre.RunSatsumaiwojima
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z w : ℕ}
open BlockTrace.HalfHaar.Dilation.SquareTail.Panel (allPrimePairs mem_physical Lattice all_prime_panel_saving)

def good (n : ℕ) := 2≤ n ∧ ∀w : ℕ,n≤ w^2 → w≤ n →
    ((allPrimePairs n w).card:ℝ)≤5000*n/(Real.log n)^2
def raw (P : Finset ℕ) := ∑x∈P,(x.minFac:ℝ)

theorem eventuallyGood : ∀ᶠ n in atTop, good n :=
  (eventually_ge_atTop 2).and all_prime_panel_saving

theorem wide (h : x∈layer n t w) (l : t≤2*w) : n≤ w^2 := by
  obtain ⟨e,_⟩ := Finset.mem_filter.mp h
  obtain ⟨_,_,a,b⟩ := Finset.mem_filter.mp e
  have u := Nat.pow_le_pow_left (b.trans l) 3
  by_contra! d
  have j : w^3≤(w^2)^2 := by
    rw [←pow_mul]
    by_cases h : w=0
    · simp [h]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide)
  have m := Nat.pow_le_pow_left d.le 2
  nlinarith only [a,u,j,m,Nat.zero_le (n^2)]

theorem tranche (g : good n) (l : t≤2*w) (r : w≤ n) :
    raw (layer n t w)*(Real.log n)^2≤5000*n*t := by
  by_cases h : (layer n t w).Nonempty
  · obtain ⟨x,v⟩ := h
    have c : ((layer n t w).card:ℝ)≤5000*n/(Real.log n)^2 :=
      le_trans (by exact_mod_cast layerCard g.1 l) (g.2 w (wide v l) r)
    have z := (le_div_iff₀ (sq_pos_of_pos (Real.log_pos
      (show 1<(n:ℝ) by exact_mod_cast g.1)))).mp c
    have a : raw (layer n t w)≤(layer n t w).card*(t:ℝ) := by
      rw [←nsmul_eq_mul,←Finset.sum_const]
      apply Finset.sum_le_sum
      intro y i
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp i).1).2.2.2
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (Real.log n)),
      mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) t)]
  rw [Finset.not_nonempty_iff_eq_empty.mp h]
  simp only [raw,Finset.sum_empty,zero_mul]
  positivity

theorem divide (a : w≤ t) :
    raw (heavy n t)=raw (heavy n w)+raw (layer n t w) := by
  have j : (heavy n t).filter (fun x => ¬w< x.minFac)=heavy n w := by
    ext x
    simp only [heavy,Finset.mem_filter]
    grind
  unfold raw layer
  rw [add_comm,←j,Finset.sum_filter_add_sum_filter_not]

theorem block (g : good n) (h : t≤ n) :
    raw (heavy n t)*(Real.log n)^2≤15000*n*t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases e : (heavy n t).Nonempty
    · obtain ⟨x,v⟩ := e
      obtain ⟨i,_,_,j⟩ := Finset.mem_filter.mp v
      have u := (locate i g.1).2.2.1
      let w := (t+1)/2
      have b : w< t := by unfold w;omega
      have c : 3*(w:ℝ)≤2*t := by exact_mod_cast (show 3*w≤2*t by unfold w;omega)
      rw [divide b.le,add_mul]
      have r := b.le.trans h
      linarith only [ih w b r,tranche g (t:=t) (by unfold w;omega) r,
        mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) n)]
    rw [Finset.not_nonempty_iff_eq_empty.mp e]
    simp only [raw,Finset.sum_empty,zero_mul]
    positivity

#print axioms eventuallyGood
#print axioms wide
#print axioms tranche
#print axioms divide
#print axioms block
end LocalLegendre.RunSatsumaiwojima
