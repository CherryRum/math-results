import Conjectures.Goldbach.LocalLegendreHybridDensity
import Conjectures.Goldbach.LocalLegendreSpectralSplit

/-! At the new boundary the right tail is absolutely small.
The complementary second moment saves a power greater than 21/100
for sufficiently small e. -/

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Hybrid
set_option maxHeartbeats 900000
open Real

open LocalLegendre.Spectral

def outer (N e : ℝ) := (Spectral.box N e).filter (fun z => 1-z.re ≤ 21/200)
def central (N e : ℝ) := (Spectral.box N e).filter (fun z => ¬1-z.re ≤ 21/200)
def saving (e : ℝ) := 1051/5000-4*e

theorem outer_exponent {e d : ℝ} (_he : 0<e) (he' : e≤1/2000)
    (hd : 0≤d) (hu : d≤21/200) :
    (1+e)*target (1-d) ≤ (2-e)*d := by
  rw [target,sub_sub_cancel,ite_eq_left hu]
  nlinarith only [hd,mul_le_mul_of_nonneg_right he' hd]

theorem middle_exponent {e d : ℝ} (he : 0<e) (hd : 21/200≤d) (hu : d≤1/2) :
    (1+e)*target (1-d) ≤ (4-e)*d-saving e := by
  rw [target,sub_sub_cancel,saving]
  split
  · have : d=21/200 := by linarith
    rw [this]; linarith
  · linarith only [he,mul_le_mul_of_nonneg_left hu he.le]

theorem far_exponent {e d : ℝ} (he : 0<e) (he' : e≤1/2000) (hd : 1/2≤d) :
    (1+e)*((12/5)*d) ≤ (4-e)*d-saving e := by
  unfold saving
  nlinarith only [hd,he,mul_le_mul_of_nonneg_right he' (by linarith : 0≤d)]

theorem refined_profiles {e : ℝ} (he : 0<e) (he' : e≤1/2000) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℝ in atTop, ∀ d : ℝ, 0 ≤ d →
      census (outer N e) d ≤ C*(log N)^23*N^((2-e)*d) ∧
      census (central N e) d ≤ C*(log N)^23*N^((4-e)*d-saving e) := by
  obtain ⟨A,hA,HA⟩ := two_sided
  obtain ⟨B,hB,HB⟩ := huxley_symmetric_zero_density
  let C := (A+B)*3^23
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by linarith : 0<1+e)).eventually_ge_atTop 2] with N hn hl ht
  intro d hd
  let T := N^(1+e)
  have np := zero_lt_one.trans hn
  have tp : 0<T := by unfold T; positivity
  have lp := Real.log_pos hn
  have hT : 2≤T := ht
  have ll : 1+log T ≤ 3*log N := by
    unfold T
    rw [Real.log_rpow np]
    nlinarith [mul_le_mul_of_nonneg_right he' lp.le]
  have scale {D f g : ℝ} (hD : 0<D) (hd' : D ≤ A+B) (hp : (1+e)*f ≤ g) :
      D*(1+log T)^23*T^f ≤ C*(log N)^23*N^g := by
    have hr : T^f ≤ N^g := by
      unfold T
      rw [←Real.rpow_mul np.le]
      exact Real.rpow_le_rpow_of_exponent_le hn.le hp
    have hl0 := Real.log_nonneg (show 1≤T by linarith)
    have hh := mul_le_mul (mul_le_mul hd' (pow_le_pow_left₀ (by positivity) ll 23)
      (by positivity) (by positivity)) hr (by positivity) (by positivity)
    rw [mul_pow] at hh
    unfold C
    exact hh.trans_eq (by ring)
  have sub (S : Finset ℂ) (u : ℝ) (hs : ∀ z ∈ S, z ∈ Spectral.box N e ∧ (1-z.re≤d → 1-z.re≤u)) :
      census S d ≤ census (Spectral.box N e) u := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.cast_nonneg _)
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(hs z hz).1,(hs z hz).2 h⟩
  constructor
  · let u := min d (21/200)
    have h0 : 0≤u := le_min hd (by linarith)
    have hu : u≤21/200 := min_le_right ..
    apply (sub (outer N e) u (fun z hz => by
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      exact ⟨hz,fun hd => le_min hd h⟩)).trans
    apply (HA hT h0 (by linarith)).trans
    exact scale hA (by linarith) ((outer_exponent he he' h0 hu).trans
      (mul_le_mul_of_nonneg_left (min_le_left ..) (by linarith)))
  · by_cases small : d < 21/200
    · have h0 : (central N e).filter (fun z => 1-z.re≤d) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨hz,h⟩ := mem_filter.mp hz
        exact (mem_filter.mp hz).2 (h.trans small.le)
      rw [census,h0,sum_empty]
      unfold C
      positivity
    apply (sub (central N e) d (fun z hz => ⟨(mem_filter.mp hz).1,id⟩)).trans
    rcases le_total d (1/2) with h|h
    · exact (HA hT hd h).trans (scale hA (by linarith)
        (middle_exponent he (le_of_not_gt small) h))
    · have q := HB hT (show 1-d ≤ 1 by linarith)
      rw [show 1-(1-d) = d by ring] at q
      have hh : census (Spectral.box N e) d =
          ∑ z∈(nontrivialZerosUpTo T).filter (fun z => 1-d≤z.re),(zeroMultiplicity z:ℝ) := by
        unfold census Spectral.box T
        congr 1
        apply filter_congr
        intro z _
        constructor <;> intro hz <;> linarith
      rw [hh]
      exact q.trans (scale hB (by linarith) (far_exponent he he' h))

#print axioms refined_profiles
end LocalLegendre.Hybrid
