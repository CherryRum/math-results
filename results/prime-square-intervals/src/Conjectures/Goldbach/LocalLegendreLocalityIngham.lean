import Conjectures.Goldbach.LocalLegendreLocalityGlobal

/-! An affine bound to the right of d = 57/200, with the intercept kept explicitly. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.Locality
set_option maxHeartbeats 1300000

open LocalLegendre.Spectral LocalLegendre.SplitLine


theorem symmetric_ingham :
    ∃ C : ℝ, 0<C ∧ ∀ {T d : ℝ}, 2 ≤ T → 0 ≤ d → d ≤ 1/2 →
      census (nontrivialZerosUpTo T) d ≤
        C*(1+log T)^8*T^(3*d/(1+d)) := by
  obtain ⟨C,hC,H⟩ := ingham_zeroDensity_with_multiplicity_log_eight
  refine ⟨2*C,by positivity,?_⟩
  intro T d hT hd hu
  let σ := 1-d
  let S := zeroDensityFinset σ T
  have hσ : σ ∈ Set.Icc (1/2:ℝ) 1 := by unfold σ; constructor <;> linarith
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
  have hh := H σ hσ T hT
  have hl : 0 ≤ log T := Real.log_nonneg (by linarith)
  rw [mul_right_comm C] at hh
  have h' := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (by linarith : log T≤1+log T) 8) hC.le)
    (by positivity))
  apply (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ)≤2)).trans_eq
  unfold inghamExponent σ
  rw [sub_sub_cancel,show 2-(1-d)=1+d by ring]
  ring

def credit : ℝ := 279/2000
def deep (N : ℝ) := (central N e).filter (fun z => ¬ 1-z.re ≤ 57/200)
def shallow (N : ℝ) := (central N e).filter (fun z => 1-z.re ≤ 57/200)

theorem deep_exponent {d : ℝ} (hd : 57/200 ≤ d) :
    e+(1+e)*(3*d/(1+d)) ≤ credit - 7/10000 + 1849/1000*d := by
  rw [←mul_div_assoc,←le_sub_iff_add_le',div_le_iff₀ (by linarith)]
  unfold credit e
  nlinarith [sq_nonneg (d-57/200)]

theorem deep_profile :
    ∀ᶠ N : ℝ in atTop, ∀ d : ℝ, 0 ≤ d →
      census (deep N) d ≤ N^(credit-7/10000)*N^(1849/1000*d) := by
  obtain ⟨C,hC,H⟩ := symmetric_ingham
  obtain ⟨B,hB,F⟩ := sum_zeroMultiplicity_nontrivialZerosUpTo_le
  filter_upwards [pay 8 hC,pay 1 hB,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < 1+e by linarith [pos_e])).eventually_ge_atTop 2]
    with N c b n t d hd
  have np : 0 < N := by linarith
  let T := N^(1+e)
  have a : 2 ≤ T := t
  have tr : 1 ≤ T := by linarith
  have inc : deep N ⊆ nontrivialZerosUpTo T := fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).1
  rw [←Real.rpow_add np]
  by_cases low : d ≤ 57/200
  · have eq : (deep N).filter (fun z => 1-z.re ≤ d) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨y,g⟩ := mem_filter.mp hz
      exact (mem_filter.mp y).2 (g.trans low)
    rw [census,eq,sum_empty]
    positivity
  rcases le_total d (1/2) with h|h
  · have u : census (deep N) d ≤ census (nontrivialZerosUpTo T) d :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ inc) (fun _ _ _ => Nat.cast_nonneg _)
    apply (u.trans (H a hd h)).trans
    apply (mul_le_mul_of_nonneg_right (c tr le_rfl) (by positivity : 0 ≤ T^(3*d/(1+d)))).trans
    unfold T
    rw [←Real.rpow_mul np.le,←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n.le (deep_exponent (le_of_not_ge low))
  have u : census (deep N) d ≤ mass (nontrivialZerosUpTo T) :=
    sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans inc) (fun _ _ _ => Nat.cast_nonneg _)
  apply (u.trans (F T a)).trans
  rw [mul_right_comm]
  have bc := b tr le_rfl
  rw [pow_one] at bc
  apply (mul_le_mul_of_nonneg_right (show B*log T ≤ N^e by linarith) (by linarith : 0 ≤ T)).trans
  unfold T
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le n.le (by unfold credit e; linarith)

#print axioms symmetric_ingham
#print axioms deep_exponent
#print axioms deep_profile
end LocalLegendre.Locality
