import Conjectures.Goldbach.LocalLegendreMatchMeanRows

/-! Uniform logarithm and prime-counting estimates on a moving multiplicative window. -/

noncomputable section
namespace LocalLegendre.MatchMean
open Finset Real Filter
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {i j k l n m r p q d N M a h A B : ℕ} {x y c t u z L : ℝ}
variable {S P Q : Finset ℕ} {f g : ℕ → ℝ} {b : Bool}
variable {H K D A₀ B₀ : ℕ} {α β ε C δ : ℝ}

open AnalyticNumberTheory.SieveMethods hiding e
open AnalyticNumberTheory.PrimeDistribution
variable {U V I J : Finset ℕ} {e : ℕ} {s t₀ y₀ ξ : ℝ}

def cut (x c : ℝ) := x/(c*log x)

def track (x δ y : ℝ) :=
  (1-δ)*log x ≤ log y ∧ log y ≤ (1+δ)*log x

def PNT (x δ y : ℝ) :=
  (1-δ)*y ≤ primePi y * log x ∧ primePi y * log x ≤ (1+δ)*y

def regular (x c δ : ℝ) :=
  3≤x ∧ 1≤log x ∧ 2≤c*log x ∧ 2≤cut x c ∧
  ∀y : ℝ,cut x c≤y → y≤4*x*(c*log x) → track x δ y ∧ PNT x δ y

theorem log_margin (cp : 0<c) (ep : 0<ε) :
    ∀ᶠ x : ℝ in atTop,log (4*(c*log x))≤ε*log x := by
  have u := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop).eventually (gt_mem_nhds (by positivity : 0<ε/2))
  filter_upwards [u,tendsto_log_atTop.eventually_ge_atTop (log (4*c)/(ε/2)),
    eventually_gt_atTop (1:ℝ)] with x l b t
  have lp := log_pos t
  change log (log x)/log x<ε/2 at l
  rw [div_lt_iff₀ lp] at l
  rw [div_le_iff₀ (by positivity : 0<ε/2)] at b
  rw [←mul_assoc,Real.log_mul (by positivity) lp.ne']
  linarith

theorem cut_exceeds (cp : 0<c) (R : ℝ) :
    ∀ᶠ x : ℝ in atTop,R ≤ cut x c := by
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.isLittleO_log_id_atTop.bound
    (by positivity : 0<1/((|R|+1)*c))] with x h l
  have xp := zero_lt_one.trans h
  have lp := log_pos h
  rw [id_eq,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos xp,abs_of_pos lp] at l
  rw [cut,le_div_iff₀ (by positivity : 0<c*log x)]
  have u : (|R|+1)*c*log x ≤ x := by
    field_simp at l
    linarith only [l]
  exact (mul_le_mul_of_nonneg_right ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
    (by positivity : 0≤c*log x)).trans (by linarith only [u])

theorem convert_bounds {P Z X : ℝ} (ep : 0<δ) (eu : δ≤1/10) (z : 0≤Z)
    (lo : (1-δ/4)*Z ≤ P) (hi : P≤(1+δ/4)*Z)
    (a : (1-δ/4)*X≤P) (b : P≤(1+δ/4)*X) :
    (1-δ)*Z≤X ∧ X≤(1+δ)*Z := by
  constructor
  · apply le_of_mul_le_mul_left _ (show 0<1+δ/4 by linarith)
    apply le_trans _ (lo.trans b)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) z
  apply le_of_mul_le_mul_left _ (show 0<1-δ/4 by linarith)
  apply (a.trans hi).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) z

#print axioms log_margin
#print axioms cut_exceeds
#print axioms convert_bounds
end LocalLegendre.MatchMean
