import RunSatsumaiwojimaResult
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

def light (n : ℕ) := rest n \ heavy n n

theorem outside (s : 2≤ n) (v : x∈light n) : x=n^2 ∨ x.minFac^3≤64*n^2 := by
  obtain ⟨h,i⟩ := Finset.mem_sdiff.mp v
  obtain ⟨l,_,_,u,_⟩ := locate h s
  by_contra! b
  exact i (Finset.mem_filter.mpr ⟨h,by omega,b.2,u⟩)

theorem little (u : 0<δ) (v : x.minFac^3≤64*n^2)
    (w : (Real.log n)^6≤(δ/16)^3*n) :
    (x.minFac:ℝ)*(Real.log n)^2≤δ/4*n := by
  have z : (x.minFac:ℝ)^3≤64*(n:ℝ)^2 := by exact_mod_cast v
  apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (by positivity)
  calc
    _ = (x.minFac:ℝ)^3*(Real.log n)^6 := by ring
    _ ≤ (64*(n:ℝ)^2)*((δ/16)^3*n) := mul_le_mul z w (by positivity) (by positivity)
    _ = _ := by ring

theorem negligible (u : 0<δ) :
    ∀ᶠ n in atTop,mass (light n)*(Real.log n)^2≤δ := by
  have a := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (2:ℕ),
    a.eventually (GoldbachOC103.eventually_power_log_bound 0 1 1 (δ/4) 2
      (by norm_num) (by positivity)),
    a.eventually (GoldbachOC103.eventually_power_log_bound 0 1 1 ((δ/16)^3) 6
      (by norm_num) (by positivity))] with n s i j
  have l := i.2
  have r := j.2
  simp only [Real.rpow_zero,Real.rpow_one,one_mul] at l r
  have p : 1≤(n:ℝ) := by exact_mod_cast (show 1≤ n by omega)
  have v : light n⊆rest n := Finset.sdiff_subset
  have c : (light n).card≤2*n+1 := by
    have z := Finset.card_le_card (v.trans (show rest n⊆row n from Finset.filter_subset _ _))
    rw [row,Nat.card_Ico,show (n+1)^2=n^2+2*n+1 by ring] at z
    omega
  have m : ((light n).card:ℝ)≤3*n := by exact_mod_cast (show (light n).card≤3*n by omega)
  have b : ∑x∈light n,(x.minFac:ℝ)*(Real.log n)^2≤
      ∑x∈light n,(δ/4*n+(if x=n^2 then δ/4*n^2 else 0:ℝ)) := by
    apply Finset.sum_le_sum
    intro x t
    by_cases e : x=n^2
    · rw [ite_eq_left e]
      have y : (x.minFac:ℝ)≤ n := by exact_mod_cast (locate (v t) s).2.2.2.1
      have d := mul_le_mul y l (sq_nonneg _) (Nat.cast_nonneg _)
      linarith only [d,show 0≤δ/4*n by positivity]
    rw [ite_eq_right e,add_zero]
    exact little u ((outside s t).resolve_left e) r
  rw [←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.sum_ite_eq'] at b
  have d : (if n^2∈light n then δ/4*n^2 else 0:ℝ)≤δ/4*n^2 := by split <;> first | exact le_rfl | positivity
  have y := mul_le_mul_of_nonneg_right (scaled s v) (sq_nonneg (Real.log n))
  unfold raw at y
  apply le_of_mul_le_mul_left _ (show 0<(n:ℝ)^2 by positivity)
  linarith only [y,b,d,mul_le_mul_of_nonneg_right m (show 0≤δ/4*n by positivity)]

#print axioms outside
#print axioms little
#print axioms negligible
end LocalLegendre.RunNakakoshiki
