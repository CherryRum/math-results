import Conjectures.Goldbach.LocalLegendreSpectralHalfWindow
import Conjectures.Goldbach.LocalLegendreSpectralSplit

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

def band (n : ℕ) :=
  nontrivialZerosUpTo (cut n) \ nontrivialZerosUpTo (((n:ℝ)^2)^(2/5:ℝ))

def keep (n : ℕ) (e : ℝ) (z : ℂ) : Prop :=
  1/12-e < 1-z.re ∧ 1 ≤ (n:ℝ)*(log n)^8*((n:ℝ)^2)^(z.re-1)

def core (n : ℕ) (e : ℝ) := (band n).filter (keep n e)

def weight (n : ℕ) (z : ℂ) := (zeroMultiplicity z:ℝ)*((n:ℝ)^2)^(z.re-1)

theorem weight_nn (n : ℕ) (z : ℂ) : 0 ≤ weight n z := by unfold weight; positivity

theorem cut_box {e : ℝ} (he : 0<e) : ∀ᶠ n : ℕ in atTop,
    band n ⊆ box n e ∧ 2 ≤ cut n ∧ cut n ≤ (n:ℝ)^2 ∧ ((n:ℝ)^2)^(2/5:ℝ) < cut n := by
  filter_upwards [half_window (τ:=2/5) (by norm_num) (by norm_num),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (swallow 4 (C:=1) (by norm_num) he),
    eventually_gt_atTop (1:ℕ)] with n hh hs hn
  refine ⟨?_,hh.1,hh.2.1,hh.2.2.1⟩
  intro z hz
  obtain ⟨a,b,c,d⟩ := mem_nontrivialZerosUpTo.mp (mem_sdiff.mp hz).1
  refine mem_nontrivialZerosUpTo.mpr ⟨a,b,c,d.trans ?_⟩
  rw [Real.rpow_add (by exact_mod_cast (show 0<n by omega) : 0<(n:ℝ)),Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (by simpa using hs) (Nat.cast_nonneg _)

theorem band_count : ∀ᶠ n : ℕ in atTop,
    ∑ z ∈ band n,(zeroMultiplicity z:ℝ) ≤ (n:ℝ)*(log n)^6 := by
  obtain ⟨C,hC,H⟩ := sum_zeroMultiplicity_nontrivialZerosUpTo_le
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [cut_box (e:=1) (by norm_num),eventually_gt_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp gn).eventually_ge_atTop (2*C)] with n h hn hl
  have h1 : 1<(n:ℝ) := by exact_mod_cast hn
  have lp := Real.log_pos h1
  have np := zero_lt_one.trans h1
  have cp : 0<cut n := by linarith [h.2.1]
  have hh := Real.log_le_log cp h.2.2.1
  rw [Real.log_pow] at hh
  norm_num at hh
  change 2*C ≤ log n at hl
  apply (sum_le_sum_of_subset_of_nonneg (show band n ⊆ nontrivialZerosUpTo (cut n)
    from sdiff_subset) (fun _ _ _ => Nat.cast_nonneg _)).trans
  apply (H _ h.2.1).trans
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C*cut n)).trans
  unfold cut
  linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (n:ℝ)*(log n)^5)]

theorem omitted_small {e : ℝ} (he : 0<e) (he' : e≤1/100) :
    ∀ᶠ n : ℕ in atTop, (log n)^2 * (∑ z ∈ (band n).filter (fun z => ¬keep n e z),
        weight n z) ≤ 2 := by
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [cut_box he,gn.eventually (right_mass he he' 2),band_count,
    eventually_gt_atTop (1:ℕ)] with n hc hm hb hn
  have h1 : 1<(n:ℝ) := by exact_mod_cast hn
  have lp := Real.log_pos h1
  have np := zero_lt_one.trans h1
  let D := (n:ℝ)*(log n)^6
  have dp : 0<D := by unfold D; positivity
  let S := (band n).filter (fun z => ¬keep n e z)
  let P (z : ℂ) := 1-z.re ≤ 1/12-e
  have sub : S.filter P ⊆ rightZeros n e := fun z hz =>
    mem_filter.mpr ⟨hc.1 (mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
  have high : (log n)^2 * (∑ z ∈ S.filter P, weight n z) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
      (fun z _ _ => weight_nn n z)) (sq_nonneg _)).trans hm
  have low : (log n)^2 * (∑ z ∈ S with ¬P z,weight n z) ≤ 1 := by
    apply le_of_mul_le_mul_left _ dp
    rw [mul_one,←mul_assoc,Finset.mul_sum]
    apply le_trans _ hb
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show S.filter (fun z => ¬P z) ⊆ band n from
        (filter_subset ..).trans (filter_subset ..)) (fun _ _ _ => Nat.cast_nonneg _))
    apply sum_le_sum
    intro z hz
    obtain ⟨hz,hp⟩ := mem_filter.mp hz
    have hsmall : (n:ℝ)*(log n)^8*((n:ℝ)^2)^(z.re-1) < 1 :=
      lt_of_not_ge fun h => (mem_filter.mp hz).2 ⟨lt_of_not_ge hp,h⟩
    unfold D weight
    linarith only [mul_le_mul_of_nonneg_left hsmall.le (Nat.cast_nonneg (α:=ℝ) (zeroMultiplicity z))]
  rw [←sum_filter_add_sum_filter_not S P]
  linarith only [high,low]


theorem band_member {n : ℕ} {z : ℂ} (hz : z ∈ band n) :
    0 < z.re ∧ z.re < 1 ∧ ((n:ℝ)^2)^(2/5:ℝ) < ‖z‖ := by
  obtain ⟨hz,hl⟩ := mem_sdiff.mp hz
  obtain ⟨a,b,c,_⟩ := mem_nontrivialZerosUpTo.mp hz
  refine ⟨b,c,lt_of_not_ge (fun h => hl (mem_nontrivialZerosUpTo.mpr
    ⟨a,b,c,(Complex.abs_im_le_norm z).trans h⟩))⟩

theorem core_reciprocal {e : ℝ} (he : 0<e) (he' : e≤1/100) :
    ∀ᶠ n : ℕ in atTop, (log n)^2 * (∑ z ∈ core n e,weight n z/‖z‖) ≤ 1 := by
  obtain ⟨C,hC,H⟩ := bulk_mass he he'
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have g : 0<gain e := by unfold gain; linarith
  filter_upwards [gn.eventually H,cut_box he,band_count,eventually_gt_atTop (1:ℕ),
    gn.eventually (swallow 27 hC g),
    gn.eventually (swallow 6 (C:=1) (r:=3/5) (by norm_num) (by norm_num))] with n h hc hb hn hs ht
  have h1 : 1<(n:ℝ) := by exact_mod_cast hn
  have lp := Real.log_pos h1
  have np := zero_lt_one.trans h1
  let S := core n e
  let L := ((n:ℝ)^2)^(2/5:ℝ)
  have lpos : 0 < L := by unfold L; positivity
  have sub : S ⊆ bulkZeros n e := by
    intro z hz
    obtain ⟨hz,hk⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hc.1 hz,not_le.mpr hk.1⟩
  let A (z : ℂ) := (zeroMultiplicity z:ℝ)*(((n:ℝ)^2)^2)^(z.re-1)
  have left : (log n)^4*(∑ z ∈ S,A z) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub
      (fun z _ _ => by positivity)).trans h) (pow_nonneg lp.le 4)).trans
    rw [Real.rpow_neg np.le,←mul_assoc,←div_eq_mul_inv,div_le_one (by positivity)]
    linarith only [hs]
  have right : (∑ z ∈ S, (zeroMultiplicity z:ℝ)/‖z‖^2) ≤ 1 := by
    calc
      _ ≤ ∑ z ∈ S,(zeroMultiplicity z:ℝ)/L^2 := by
        apply sum_le_sum
        intro z hz
        have hl : L < ‖z‖ := (band_member (mem_filter.mp hz).1).2.2
        gcongr
      _ ≤ 1 := by
        rw [←Finset.sum_div,div_le_one (by positivity)]
        apply ((sum_le_sum_of_subset_of_nonneg (show S ⊆ band n from filter_subset ..)
          (fun _ _ _ => Nat.cast_nonneg _)).trans hb).trans
        have eq : L^2 = (n:ℝ)*n^(3/5:ℝ) := by
          unfold L
          rw [←Real.rpow_natCast_mul np.le,←Real.rpow_mul_natCast np.le,
            show (↑(2:ℕ):ℝ)*(2/5)*↑(2:ℕ)=1+3/5 by norm_num,Real.rpow_add np,Real.rpow_one]
        rw [eq]
        exact mul_le_mul_of_nonneg_left (by simpa using ht) np.le
  have both : 2*((log n)^2*∑ z ∈ S,weight n z/‖z‖) ≤
      (log n)^4*(∑ z ∈ S,A z)+(∑ z ∈ S, (zeroMultiplicity z:ℝ)/‖z‖^2) := by
    rw [←mul_assoc,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro z hz
    have eq : (((n:ℝ)^2)^2)^(z.re-1) = (((n:ℝ)^2)^(z.re-1))^2 := by
      rw [←Real.rpow_natCast_mul (sq_nonneg (n:ℝ)),←Real.rpow_mul_natCast (sq_nonneg (n:ℝ)),
        mul_comm (z.re-1)]
    unfold A weight
    rw [eq]
    simp only [div_eq_mul_inv,←inv_pow]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (zeroMultiplicity z))
      (sq_nonneg ((log n)^2*((n:ℝ)^2)^(z.re-1)-‖z‖⁻¹))]
  change (log n)^2 * (∑ z ∈ S,weight n z/‖z‖) ≤ 1
  linarith only [left,right,both]

end LocalLegendre.Spectral
