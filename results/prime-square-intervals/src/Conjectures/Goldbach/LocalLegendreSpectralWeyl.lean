import Conjectures.Goldbach.LocalLegendreSpectralBudget
import AnalyticNumberTheory.PrimeDistribution.PointwiseZetaDensity

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

def box (N e : ℝ) := nontrivialZerosUpTo (N^(1+e))

def rightZeros (N e : ℝ) := (box N e).filter (fun z => 1-z.re ≤ 1/12-e)
def bulkZeros (N e : ℝ) := (box N e).filter (fun z => ¬1-z.re ≤ 1/12-e)

def census (S : Finset ℂ) (d : ℝ) :=
  ∑ z ∈ S with 1-z.re ≤ d, (zeroMultiplicity z:ℝ)

theorem weyl_census :
    ∃ C : ℝ, 0<C ∧ ∀ {T d : ℝ}, 2 ≤ T → 0 ≤ d → d ≤ 1/4 →
      census (nontrivialZerosUpTo T) d ≤
        C*(1+log T)^23*T^((5/3)*d/(1-2*d)) := by
  obtain ⟨C,hC,H⟩ := weyl_zeta_density
  refine ⟨2*C,by positivity,?_⟩
  intro T d hT hd hu
  let σ := 1-d
  let S := zeroDensityFinset σ T
  have hσ : σ ∈ Set.Icc (3/4:ℝ) 1 := by unfold σ; constructor <;> linarith
  have sp : 0<σ := by linarith [hσ.1]
  have sub : (nontrivialZerosUpTo T).filter (fun z => 1-z.re ≤ d) ⊆ S ∪ S.image star := by
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    have β : σ ≤ z.re := by dsimp [σ]; linarith
    have sym := mem_zeroDensityFinsetSymmetric.mpr (mem_nontrivialZerosUpTo.mp hz)
    rcases mem_union.mp sym with h|h
    · obtain ⟨a,_,b,c,f⟩ := mem_zeroDensityFinset.mp h
      exact mem_union_left _ (mem_zeroDensityFinset.mpr ⟨a,β,b,c,f⟩)
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      obtain ⟨a,_,b,c,f⟩ := mem_zeroDensityFinset.mp hw
      exact mem_union_right _ (mem_image.mpr ⟨w,mem_zeroDensityFinset.mpr
        ⟨a,by simpa using β,b,c,f⟩,rfl⟩)
  have dis : Disjoint S (S.image star) := by
    apply disjoint_left.mpr
    intro z hz he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    have hp := (mem_zeroDensityFinset.mp hz).2.2.2.1
    have hq := (mem_zeroDensityFinset.mp hw).2.2.2.1
    change 0 < -w.im at hp
    linarith
  have eq : (∑ z ∈ S,(zeroMultiplicity (star z):ℝ)) =
      ∑ z ∈ S,(zeroMultiplicity z:ℝ) := by
    apply sum_congr rfl
    intro z hz
    obtain ⟨_,h,h',_⟩ := mem_zeroDensityFinset.mp hz
    exact congrArg Nat.cast (analyticOrderNatAt_riemannZeta_star (sp.trans_le h) h')
  unfold census
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)).trans
  rw [sum_union dis,sum_image (fun _ _ _ _ h => star_injective h),eq,←two_mul]
  have hh := H hσ hT
  rw [show 1-σ = d by unfold σ; ring,show 2*σ-1=1-2*d by unfold σ; ring] at hh
  have ht : 0<T := by linarith
  have hl : 0 ≤ log T := log_nonneg (by linarith)
  have hb : (log T)^12 ≤ (1+log T)^23 :=
    (pow_le_pow_left₀ hl (by linarith : log T≤1+log T) 12).trans
      (pow_le_pow_right₀ (by linarith) (by decide))
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hb
    (by positivity))) (by norm_num : (0:ℝ)≤2)).trans_eq
  ring

private theorem right_exponent {e d : ℝ} (he : 0<e) (he' : e ≤ 1/100)
    (hd : 0≤d) (hu : d ≤ 1/12-e) :
    (1+e)*((5/3)*d/(1-2*d)) ≤ (2-e)*d := by
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by linarith : 0<1-2*d)).mpr
  have h : (1+e)*(5/3) ≤ (2-e)*(1-2*d) := by
    nlinarith [mul_nonneg (by linarith : 0≤2-e) (sub_nonneg.mpr hu),
      mul_nonneg he.le (show 0≤1/100-e by linarith)]
  linarith only [mul_le_mul_of_nonneg_right h hd]

private theorem bulk_exponent {e d : ℝ} (he : 0<e) (he' : e ≤ 1/100)
    (hd : 1/12-e ≤ d) (hu : d ≤ 1/8) :
    (1+e)*((5/3)*d/(1-2*d)) ≤ (4-e)*d-(1/6-4*e) := by
  have h0 : 0 ≤ d := by linarith
  have h1 : 0 ≤ (d-1/12+e)*(1/8-d) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : (5/3)*d/(1-2*d) ≤ 3*d-1/12+e := by
    apply (div_le_iff₀ (by linarith : 0<1-2*d)).mpr
    nlinarith only [h1,hd,he,mul_nonneg he.le h0]
  apply (mul_le_mul_of_nonneg_left h2 (by linarith : 0≤1+e)).trans
  nlinarith only [hd,he,mul_nonneg he.le (sub_nonneg.mpr he'),
    mul_nonneg he.le (sub_nonneg.mpr hu)]

private theorem tail_exponent {e d : ℝ} (he : 0<e) (he' : e ≤ 1/100) (hd : 1/8≤d) :
    (1+e)*((12/5)*d) ≤ (4-e)*d-(1/6-4*e) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr he') (show 0 ≤ d by linarith)]

def gain (e : ℝ) := 1/6-4*e

theorem profiles {e : ℝ} (he : 0<e) (he' : e≤1/100) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℝ in atTop, ∀ d : ℝ, 0 ≤ d →
      census (rightZeros N e) d ≤ C*(log N)^23*N^((2-e)*d) ∧
      census (bulkZeros N e) d ≤ C*(log N)^23*N^((4-e)*d-gain e) := by
  obtain ⟨A,hA,HA⟩ := weyl_census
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
  have sub (S : Finset ℂ) (u : ℝ) (hs : ∀ z ∈ S, z ∈ box N e ∧ (1-z.re≤d → 1-z.re≤u)) :
      census S d ≤ census (box N e) u := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.cast_nonneg _)
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(hs z hz).1,(hs z hz).2 h⟩
  constructor
  · let u := min d (1/12-e)
    have h0 : 0≤u := le_min hd (by linarith)
    have hu : u≤1/12-e := min_le_right ..
    apply (sub (rightZeros N e) u (fun z hz => by
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      exact ⟨hz,fun hd => le_min hd h⟩)).trans
    apply (HA hT h0 (by linarith)).trans
    exact scale hA (by linarith) ((right_exponent he he' h0 hu).trans
      (mul_le_mul_of_nonneg_left (min_le_left ..) (by linarith)))
  · by_cases small : d < 1/12-e
    · have h0 : (bulkZeros N e).filter (fun z => 1-z.re≤d) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨hz,h⟩ := mem_filter.mp hz
        exact (mem_filter.mp hz).2 (h.trans small.le)
      rw [census,h0,sum_empty]
      unfold C
      positivity
    apply (sub (bulkZeros N e) d (fun z hz => ⟨(mem_filter.mp hz).1,id⟩)).trans
    rcases le_total d (1/8) with h|h
    · exact (HA hT hd (by linarith)).trans (scale hA (by linarith)
        (bulk_exponent he he' (le_of_not_gt small) h))
    · have q := HB hT (show 1-d ≤ 1 by linarith)
      rw [show 1-(1-d) = d by ring] at q
      have hh : census (box N e) d =
          ∑ z∈(nontrivialZerosUpTo T).filter (fun z => 1-d≤z.re),(zeroMultiplicity z:ℝ) := by
        unfold census box T
        congr 1
        apply filter_congr
        intro z _
        constructor <;> intro hz <;> linarith
      rw [hh]
      exact q.trans (scale hB (by linarith) (tail_exponent he he' h))

#print axioms profiles
end LocalLegendre.Spectral
