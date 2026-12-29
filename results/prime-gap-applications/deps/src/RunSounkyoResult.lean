import RunSounkyoGrid
noncomputable section
namespace LocalLegendre.RunSounkyo
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y r₁ r₂ c : ℝ}
open MeasureTheory

variable {A D₁ U₁ w : ℝ} {f : ℝ → ℝ}

open RunAsahidake (Grid)
open AnalyticNumberTheory.PrimeDistribution (primePi)
open AnalyticNumberTheory.SieveMethods (primeFinset mem_primeFinset_iff)

theorem stepLimit : Tendsto step atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem close (v : 1≤ n) (b : 0≤κ) (h : MatchMean.PNT n κ (n*x))
    (t : x≤D₁) : |F n x-x|≤κ*D₁ := by
  have a : 0<(n:ℝ) := by exact_mod_cast v
  rw [F,step,div_mul_eq_mul_div,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ a,div_le_iff₀ a]
  obtain ⟨l,r⟩ := h
  have u := mul_le_mul_of_nonneg_left t (show 0≤κ*n by positivity)
  constructor <;> linarith only [l,r,u]

theorem uniform (a : 0<A) (b : 0<D₁) (e : 0<δ) :
    ∀ᶠ n in atTop,ready n A D₁ δ := by
  let κ := min (1/10) (δ/D₁)
  have i : 0<κ := by unfold κ;positivity
  have j : κ≤1/10 := min_le_left _ _
  have l := (le_div_iff₀ b).mp (show κ≤δ/D₁ from min_le_right _ _)
  have w := tendsto_natCast_atTop_atTop (R:=ℝ)
  have z := Real.tendsto_log_atTop.comp w
  filter_upwards [eventually_ge_atTop 1,stepLimit.eventually (gt_mem_nhds e),
    w.eventually (MatchMean.typical zero_lt_one i j),z.eventually_ge_atTop (1/A),
    z.eventually_ge_atTop D₁] with n v s u f y
  change 1/A≤Real.log n at f
  change D₁≤Real.log n at y
  change MatchMean.regular n 1 κ at u
  refine ⟨v,s.le,?_⟩
  intro x t
  have g : 0<Real.log n := b.trans_le y
  have r : MatchMean.cut n 1≤ n*x := by
    rw [MatchMean.cut,one_mul,div_le_iff₀ g]
    have p := (div_le_iff₀ a).mp f
    have q := (mul_le_mul_of_nonneg_right t.1 g.le)
    linarith only [mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) n)]
  have m : (n:ℝ)*x≤4*n*(1*Real.log n) := by
    linarith only [mul_le_mul_of_nonneg_left (t.2.trans y) (Nat.cast_nonneg (α:=ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) g.le]
  exact (close v i.le (u.2.2.2.2 _ r m).2 t.2).trans l

theorem size (g : ready n A D₁ δ) (i : A≤ x) (l : x≤ y) (j : y≤D₁) :
    step n*(tags n x y).card≤ y-x+2*δ := by
  rw [card l]
  linarith only [(abs_le.mp (g.2.2 x ⟨i,l.trans j⟩)).1,
    (abs_le.mp (g.2.2 y ⟨i.trans l,j⟩)).2]

#print axioms stepLimit
#print axioms close
#print axioms uniform
#print axioms size
end LocalLegendre.RunSounkyo
