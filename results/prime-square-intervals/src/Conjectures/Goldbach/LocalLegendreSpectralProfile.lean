import Conjectures.Goldbach.LocalLegendreSpectralRotation

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

def thetaPart (n : ℕ) (u : ℝ) :=
  Chebyshev.theta (position n u) - Chebyshev.theta ((n:ℝ)^2)

def low (n : ℕ) := ((n:ℝ)^2)^(2/5:ℝ)

private theorem low_error : ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, (n:ℝ)^2 ≤ y → y ≤ (n:ℝ)^2+2*n →
    (log n)^2 * ‖zeroPath n (low n) y - zeroPath n (low n) ((n:ℝ)^2)‖ ≤ 2*n := by
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [((tendsto_pow_atTop (by decide : 2≠(0:ℕ))).comp gn).eventually
    (mass_saving (τ:=2/5) (by norm_num) (by norm_num) 2),eventually_gt_atTop (1:ℕ)]
    with n H hn
  intro y hy hu
  have h1 : 1<(n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans h1
  have lp := Real.log_pos h1
  have hl := Real.log_le_log np (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith)
  let M := ∑ z ∈ nontrivialZerosUpTo (low n),weight n z
  have hh : (log n)^2*M ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lp.le hl 2)
    (sum_nonneg (s:=nontrivialZerosUpTo (low n)) (fun z _ => weight_nn n z))).trans H
  apply (mul_le_mul_of_nonneg_left (low_increment np le_rfl hy (low n)) (sq_nonneg _)).trans
  change (log n)^2*((y-(n:ℝ)^2)*M) ≤ _
  linarith only [hu,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hy)]

private theorem packet_error :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ u ∈ domain n,
      (log n)^2 * ‖packet n (2/5) (cut n) ((n:ℝ)^2) (position n u)
        - ((n:ℂ)*u-↑(thetaPart n u))‖ ≤ C*n := by
  obtain ⟨D,hD,H⟩ := path_remainder
  have lp2 : 0 < log 2 := Real.log_pos one_lt_two
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  refine ⟨80*D+7,by positivity,?_⟩
  filter_upwards [cut_box (e:=1) (by norm_num),low_error,eventually_ge_atTop (2:ℕ),
    gn.eventually (swallow 4 (C:=32/log 2) (r:=1) (by positivity) (by norm_num)),
    gn.eventually (swallow 2 (C:=1) (r:=1) (by positivity) (by norm_num))]
    with n ht hl hn hw hs
  intro u hu
  let X := (n:ℝ)^2
  let y := position n u
  let T := cut n
  let B := (log n)^2
  have h1 : 1<(n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans h1
  have lp := Real.log_pos h1
  have bp : 0<B := by unfold B; positivity
  obtain ⟨lo,hi,hpos⟩ := position_bounds h1 hu
  have er (v : ℝ) (h : X≤v) (h' : v ≤ X+2*n) :
      B*‖remZ X T v‖ ≤ 40*D*n := by
    apply (mul_le_mul_of_nonneg_left (H n hn T ht.2.1 ht.2.2.1 v h h') bp.le).trans_eq
    unfold B T cut
    field_simp
  have ppb : B*‖((pp y-pp X:ℝ):ℂ)‖ ≤ n := by
    rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (pp_mono lo))]
    have hh := (sub_le_sub (pp_mono hi) (le_refl (pp X))).trans (proper_power_cost hn)
    apply (mul_le_mul_of_nonneg_left hh bp.le).trans
    change 32/log 2*(log n)^4 ≤ (n:ℝ)^(1:ℝ) at hw
    rw [Real.rpow_one] at hw
    unfold B
    linarith only [hw]
  have len : B*‖((y-X-n*u:ℝ):ℂ)‖ ≤ 4*n := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left hpos bp.le).trans
    have hsmall : B ≤ n := by simpa [B] using hs
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hsmall (by norm_num)
  have eq : packet n (2/5) (cut n) ((n:ℝ)^2) (position n u)
        - ((n:ℂ)*u-↑(thetaPart n u)) =
      (remZ X T y - remZ X T X) - (zeroPath n (low n) y-zeroPath n (low n) X) -
      ((pp y-pp X:ℝ):ℂ) + ((y-X-n*u:ℝ):ℂ) := by
    unfold packet remZ zeroPath pp thetaPart
    dsimp only [X,y,T,low]
    push_cast
    ring
  rw [eq]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans
    (add_le_add ((norm_sub_le ..).trans (add_le_add
      ((norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)) le_rfl)) le_rfl)) bp.le).trans
  have l : B*‖zeroPath n (low n) y - zeroPath n (low n) X‖ ≤ 2*n := hl y lo hi
  linarith only [l,ppb,len,er y lo hi,er X le_rfl (by linarith : X ≤ X+2*n)]


def reading (n : ℕ) (e u : ℝ) := ‖(u:ℂ)-poly n e u‖

/-- One finite rotation sum, independent of u except for the pure phases.
The estimate is simultaneous for all u, regardless of primality in the row. -/
theorem profile {e : ℝ} (he : 0<e) (he' : e≤1/100) :
    ∃ A : ℝ, 0<A ∧ ∀ᶠ n : ℕ in atTop, ∀ u ∈ domain n,
      (log n)^2*‖(u:ℂ)-poly n e u-↑(thetaPart n u/(n:ℝ))‖ ≤ A := by
  obtain ⟨C,hC,H⟩ := packet_error
  refine ⟨C+16,by positivity,?_⟩
  filter_upwards [H,replace_rays he he',cut_box he,eventually_gt_atTop (1:ℕ)] with n h hr hl hn
  intro u hu
  let P := packet n (2/5) (cut n) ((n:ℝ)^2) (position n u)
  let B := (log n)^2
  have h1 : 1<(n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans h1
  have vu : u/n ≤ 1 := (div_le_one np).mpr (hu.2.1.trans (two_of_one_lt h1))
  have hp : B*‖P-(n:ℂ)*poly n e u‖ ≤ 16*n := by
    unfold P poly
    rw [packet_eq h1 hl.2.2.2,Complex.ofReal_pow,Complex.ofReal_natCast,←mul_assoc,←sq,
      ←mul_sub,norm_mul,norm_pow,Complex.norm_natCast,mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (hr _ ⟨div_nonneg hu.1 np.le,vu⟩) (sq_nonneg _)).trans
    field_simp
    linarith [hu.2.1]
  have eq : (n:ℂ)*((u:ℂ)-poly n e u-↑(thetaPart n u/(n:ℝ))) =
      (P-n*poly n e u) - (P-((n:ℂ)*u-↑(thetaPart n u))) := by
    have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n≠0)
    push_cast
    field_simp
    ring
  have hh : B*‖P-((n:ℂ)*u-↑(thetaPart n u))‖ ≤ C*n := h u hu
  apply le_of_mul_le_mul_left _ np
  have hnorm (z : ℂ) : (n:ℝ)*‖z‖ = ‖(n:ℂ)*z‖ := by rw [norm_mul,Complex.norm_natCast]
  rw [mul_left_comm,hnorm,eq]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (sq_nonneg _)).trans
  change B*_ ≤ _
  linarith only [hh,hp]

theorem theta_nonnegative {n : ℕ} (hn : 1<(n:ℝ)) {u : ℝ} (hu : u ∈ domain n) :
    0 ≤ thetaPart n u := sub_nonneg.mpr (Chebyshev.theta_mono (position_bounds hn hu).1)

theorem reading_precision {e : ℝ} (he : 0<e) (he' : e≤1/100) :
    ∃ A : ℝ, 0<A ∧ ∀ᶠ n : ℕ in atTop, ∀ u ∈ domain n,
      |reading n e u-thetaPart n u/(n:ℝ)| ≤ A/(log n)^2 := by
  obtain ⟨A,hA,H⟩ := profile he he'
  refine ⟨A,hA,?_⟩
  filter_upwards [H,eventually_gt_atTop (1:ℕ)] with n h hn
  have h1 : 1<(n:ℝ) := by exact_mod_cast hn
  intro u hu
  have hp := div_nonneg (theta_nonnegative h1 hu) (Nat.cast_nonneg n)
  have hh := abs_norm_sub_norm_le ((u:ℂ)-poly n e u) (↑(thetaPart n u/(n:ℝ)):ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg hp] at hh
  exact hh.trans ((le_div_iff₀' (pow_pos (Real.log_pos h1) 2)).mpr (h u hu))

#print axioms profile
#print axioms reading_precision

end LocalLegendre.Spectral
