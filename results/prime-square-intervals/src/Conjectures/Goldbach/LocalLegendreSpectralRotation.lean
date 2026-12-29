import Conjectures.Goldbach.LocalLegendreSpectralCore

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

def ray (n : ℕ) (z : ℂ) (v : ℝ) :=
  coeff ((n:ℝ)^2) z/z * (Complex.exp (z*v)-1)

def rotation (n : ℕ) (z : ℂ) (v : ℝ) :=
  coeff ((n:ℝ)^2) z/z * (Complex.exp (Complex.I*↑(z.im*v))-1)

theorem ray_error {n : ℕ} (hn : 1<(n:ℝ)) {z : ℂ} (hz : z ∈ band n)
    {v : ℝ} (hv : 0≤v) (h : v≤1) :
    ‖ray n z v - rotation n z v‖ ≤ 2*v*(weight n z / ‖z‖) := by
  obtain ⟨a,b,_⟩ := band_member hz
  have np := zero_lt_one.trans hn
  have r : 0 ≤ z.re*v := mul_nonneg a.le hv
  have r' := mul_le_of_le_one_left hv b.le
  have eq : z*(v:ℂ) = ↑(z.re*v) + Complex.I*↑(z.im*v) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have hi : ‖Complex.exp (↑(z.re*v):ℂ)-1‖ ≤ 2*v := by
    have he : ‖(↑(z.re*v):ℂ)‖ = z.re*v := by rw [Complex.norm_real,Real.norm_of_nonneg r]
    apply (Complex.norm_exp_sub_one_le (he.le.trans (r'.trans h))).trans
    rw [he]
    gcongr
  rw [ray,rotation,←mul_sub,sub_sub_sub_cancel_right,eq,Complex.exp_add,
    ←sub_one_mul,norm_mul,norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one,
    norm_div,coeff_norm (by positivity)]
  rw [mul_comm (2*v)]
  exact mul_le_mul_of_nonneg_left hi (div_nonneg (weight_nn n z) (norm_nonneg _))

theorem ray_small {n : ℕ} (hn : 1<(n:ℝ)) {z : ℂ} (hz : z ∈ band n)
    {v : ℝ} (hv : 0≤v) (h : v≤1) :
    ‖ray n z v‖ ≤ 3*v*weight n z := by
  have hl : 1 ≤ ‖z‖ := (Real.one_le_rpow (one_le_pow₀ hn.le) (by norm_num :
    (0:ℝ)≤2/5)).trans (band_member hz).2.2.le
  have zp : 0<‖z‖ := zero_lt_one.trans_le hl
  have np := zero_lt_one.trans hn
  have hr : ‖rotation n z v‖ ≤ weight n z*v := by
    rw [rotation,norm_mul,norm_div,coeff_norm (by positivity)]
    have hb : ‖Complex.exp (Complex.I*↑(z.im*v))-1‖ ≤ ‖z‖*v := by
      apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hv]
      exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) hv
    apply (mul_le_mul_of_nonneg_left hb (div_nonneg (weight_nn n z) zp.le)).trans_eq
    rw [←mul_assoc,div_mul_cancel₀ _ zp.ne']
  have he := (norm_sub_le (ray n z v - rotation n z v) (-rotation n z v))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at he
  linarith only [he,hr,ray_error hn hz hv h,mul_le_mul_of_nonneg_left
    (div_le_self (weight_nn n z) hl) hv]

def poly (n : ℕ) (e u : ℝ) : ℂ :=
  (n:ℂ)*∑ z ∈ core n e, rotation n z (u/n)

theorem replace_rays {e : ℝ} (he : 0<e) (he' : e≤1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ v ∈ Set.Icc (0:ℝ) 1,
      (log n)^2 * ‖(∑ z ∈ band n,ray n z v) -
        (∑ z ∈ core n e,rotation n z v)‖ ≤ 8*v := by
  filter_upwards [core_reciprocal he he',omitted_small he he',eventually_gt_atTop (1:ℕ)]
    with n h1 h2 hn
  intro v hv
  have np : 1<(n:ℝ) := by exact_mod_cast hn
  let S := core n e
  let F := (band n).filter (fun z => ¬keep n e z)
  have hc : (log n)^2*‖∑ z ∈ S,(ray n z v-rotation n z v)‖ ≤ 2*v := by
    have hh := (norm_sum_le ..).trans (sum_le_sum (s:=S) (fun z hz =>
      ray_error np (mem_filter.mp hz).1 hv.1 hv.2))
    rw [←Finset.mul_sum] at hh
    change (log n)^2*(∑ z ∈ S,weight n z/‖z‖) ≤ 1 at h1
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (log n)),
      mul_le_mul_of_nonneg_left h1 hv.1]
  have hf : (log n)^2*‖∑ z ∈ F,ray n z v‖ ≤ 6*v := by
    have hh := (norm_sum_le ..).trans (sum_le_sum (s:=F) (fun z hz =>
      ray_small np (mem_filter.mp hz).1 hv.1 hv.2))
    rw [←Finset.mul_sum] at hh
    change (log n)^2*(∑ z ∈ F,weight n z) ≤ 2 at h2
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (log n)),
      mul_le_mul_of_nonneg_left h2 hv.1]
  rw [←sum_filter_add_sum_filter_not (band n) (keep n e) (fun z => ray n z v),
    add_sub_right_comm,core,←sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) (sq_nonneg _)).trans
  dsimp only [S,F,core] at hc hf
  linarith only [hc,hf]


def position (n : ℕ) (u : ℝ) := (n:ℝ)^2*exp (u/n)

def domain (n : ℕ) := {u : ℝ | 0≤u ∧ u≤2 ∧ position n u ≤ (n:ℝ)^2+2*n}

theorem two_of_one_lt {n : ℕ} (hn : 1<(n:ℝ)) : 2≤(n:ℝ) := by
  have h : 1<n := by exact_mod_cast hn
  exact_mod_cast (show 2≤n by omega)

theorem position_bounds {n : ℕ} (hn : 1<(n:ℝ)) {u : ℝ} (hu : u ∈ domain n) :
    (n:ℝ)^2 ≤ position n u ∧ position n u ≤ (n:ℝ)^2+2*n ∧
    |position n u-(n:ℝ)^2-n*u| ≤ 4 := by
  have np := zero_lt_one.trans hn
  have vp := div_nonneg hu.1 np.le
  have vu : u/n ≤ 1 := (div_le_one np).mpr (hu.2.1.trans (two_of_one_lt hn))
  have hh := Real.norm_exp_sub_one_sub_id_le
    (show ‖u/n‖ ≤ 1 by rw [Real.norm_of_nonneg vp]; exact vu)
  have hl : |position n u-(n:ℝ)^2-n*u| ≤ 4 := by
    have eq : position n u-(n:ℝ)^2-n*u =
        (n:ℝ)^2*(exp (u/n)-1-u/n) := by unfold position; field_simp
    rw [eq,abs_mul,abs_of_nonneg (sq_nonneg _)]
    rw [Real.norm_eq_abs,Real.norm_of_nonneg vp] at hh
    apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    rw [div_pow,mul_div_cancel₀ _ (by positivity : (n:ℝ)^2 ≠ 0)]
    nlinarith [hu.1,hu.2.1]
  refine ⟨le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.mpr vp),?_,hl⟩
  exact hu.2.2

theorem packet_eq {n : ℕ} (hn : 1<(n:ℝ)) (hl : ((n:ℝ)^2)^(2/5:ℝ) < cut n)
    (u : ℝ) :
    packet n (2/5) (cut n) ((n:ℝ)^2) (position n u) =
      (((n:ℝ)^2:ℝ):ℂ)*∑ z ∈ band n,ray n z (u/n) := by
  have np := zero_lt_one.trans hn
  let L := ((n:ℝ)^2)^(2/5:ℝ)
  have sub : nontrivialZerosUpTo L ⊆ nontrivialZerosUpTo (cut n) := by
    intro z hz
    obtain ⟨a,b,c,d⟩ := mem_nontrivialZerosUpTo.mp hz
    exact mem_nontrivialZerosUpTo.mpr ⟨a,b,c,d.trans hl.le⟩
  have h (T : ℝ) : zeroPath n T (position n u) - zeroPath n T ((n:ℝ)^2) =
      (((n:ℝ)^2:ℝ):ℂ)*∑ z ∈ nontrivialZerosUpTo T,ray n z (u/n) := by
    have he : shift ((n:ℝ)^2) (position n u) = u/n := by
      rw [shift,position,Real.log_mul (by positivity) (by positivity),Real.log_exp]
      ring
    rw [zeroPath,zeroPath,←mul_sub,he,show shift ((n:ℝ)^2) ((n:ℝ)^2) = 0 from sub_self _]
    unfold primitive wave
    rw [←sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro z _
    simp [ray,mul_sub]
  rw [packet,h,h,band,sum_sdiff_eq_sub sub,mul_sub]

end LocalLegendre.Spectral
