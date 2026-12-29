import Conjectures.Goldbach.LocalLegendreAmplifyDensity
import Conjectures.Goldbach.LocalLegendreSpectralSplit

/-! At height N^(1+e) use the detector with parameter 10e.
The limiting cut is at real part 5/6. -/

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Amplify
set_option maxHeartbeats 900000
open Real

open LocalLegendre.Spectral

def outer (N e : ℝ) := (Spectral.box N e).filter (fun z => 1-z.re ≤ edge (10*e))
def central (N e : ℝ) := (Spectral.box N e).filter (fun z => ¬1-z.re ≤ edge (10*e))
def saving (e : ℝ) := 1/3-24*e

theorem outer_exponent {e d : ℝ} (he : 0<e) (hd : 0≤d) (hu : d ≤ edge (10*e)) :
    (1+e)*rate (10*e) d ≤ (2-e)*d := by
  rw [rate,ite_eq_left hu,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd
  nlinarith

theorem middle_exponent {e d : ℝ} (he : 0<e) (he' : e≤1/10000)
    (hd : edge (10*e) ≤ d) (hu : d≤1/2) :
    (1+e)*rate (10*e) d ≤ (4-e)*d-saving e := by
  unfold rate saving
  split
  · rename_i h
    have dp : 0 ≤ d := by unfold edge at hd; linarith
    have p := outer_exponent he dp h
    rw [rate,ite_eq_left h] at p
    apply p.trans
    unfold edge at hd
    linarith
  · nlinarith only [he,mul_le_mul_of_nonneg_left hu he.le,mul_le_mul_of_nonneg_left he' he.le]

theorem far_exponent {e d : ℝ} (he : 0<e) (he' : e≤1/10000) (hd : 1/2≤d) :
    (1+e)*((12/5)*d) ≤ (4-e)*d-saving e := by
  unfold saving
  nlinarith only [hd,he,mul_le_mul_of_nonneg_right he' (by linarith : 0≤d)]

theorem refined_profiles {e : ℝ} (he : 0<e) (he' : e≤1/10000) :
    ∃ j : ℕ, ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℝ in atTop, ∀ d : ℝ, 0 ≤ d →
      census (outer N e) d ≤ C*(log N)^j*N^((2-e)*d) ∧
      census (central N e) d ≤ C*(log N)^j*N^((4-e)*d-saving e) := by
  obtain ⟨m,A,hA,HA⟩ := two_sided (e:=10*e) ⟨by linarith,by linarith⟩
  let j := m+23
  have bound : edge (10*e) ∈ Set.Icc (0:ℝ) (1/2) := by unfold edge; constructor <;> linarith
  obtain ⟨B,hB,HB⟩ := huxley_symmetric_zero_density
  let C := (A+B)*3^j
  refine ⟨j,C,by unfold C; positivity,?_⟩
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
      D*(1+log T)^j*T^f ≤ C*(log N)^j*N^g := by
    have hr : T^f ≤ N^g := by
      unfold T
      rw [←Real.rpow_mul np.le]
      exact Real.rpow_le_rpow_of_exponent_le hn.le hp
    have hl0 := Real.log_nonneg (show 1≤T by linarith)
    have hh := mul_le_mul (mul_le_mul hd' (pow_le_pow_left₀ (by positivity) ll j)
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
  · let u := min d (edge (10*e))
    have h0 : 0≤u := le_min hd bound.1
    have hu : u≤edge (10*e) := min_le_right ..
    apply (sub (outer N e) u (fun z hz => by
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      exact ⟨hz,fun hd => le_min hd h⟩)).trans
    apply (HA hT h0 (hu.trans bound.2)).trans
    exact scale hA (by linarith) ((outer_exponent he h0 hu).trans
      (mul_le_mul_of_nonneg_left (min_le_left ..) (by linarith)))
  · by_cases small : d < edge (10*e)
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
        (middle_exponent he he' (le_of_not_gt small) h))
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
      have hpow : (1+log T)^23 ≤ (1+log T)^j :=
        pow_le_pow_right₀ (by linarith [Real.log_nonneg (show 1≤T by linarith)])
          (by unfold j; omega)
      apply (q.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB.le)
        (by positivity))).trans
      exact (scale hB (by linarith) (far_exponent he he' h))

#print axioms refined_profiles
end LocalLegendre.Amplify
