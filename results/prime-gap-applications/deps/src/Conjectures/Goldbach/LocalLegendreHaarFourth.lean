import Conjectures.Goldbach.LocalLegendreHaarSpread

/-! Any fixed power saving for the specified local positive fourth moment
rules out all sufficiently large empty square intervals. -/
noncomputable section
open Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar

def fourthConstant : ℝ := 81/(32*256*96^5)

theorem fourth_gap {α δ A : ℝ} (ha : 1/6<α) (ha' : α<1) (dp : 0<δ) (ap : 0<A) :
    ∀ᶠ N : ℕ in atTop, rowPrimes N=0 →
      ∃ j a : ℕ, (a=N^2 ∨ a=N^2+N) ∧ (span N j:ℝ)≤3*(N:ℝ)^α*N ∧
        let h := (span N j:ℝ)
        A*h^5/h^δ < localMoment 4 a (span N j) (reach (h/(96*(log N)^2))) := by
  have cpos : 0<fourthConstant := by norm_num [fourthConstant]
  have natTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have small := (isLittleO_log_rpow_rpow_atTop 9 dp).bound
    (show 0<fourthConstant/(2*A) by positivity)
  filter_upwards [empty_forces_local_moment 4 ha ha',natTop.eventually small,
    eventually_ge_atTop (2:ℕ)] with N force sm hn
  intro empty
  obtain ⟨j,a,start,size,low⟩ := force empty
  refine ⟨j,a,start,size,?_⟩
  let h := (span N j:ℝ)
  let l := log (N:ℝ)
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp : 0<l := log_pos (by exact_mod_cast hn)
  have nh : (N:ℝ)≤h := by
    have w : N≤2^j*N := by simpa only [one_mul] using Nat.mul_le_mul_right N (Nat.one_le_pow j 2 (by decide))
    change (N:ℝ)≤((2^j*N:ℕ):ℝ)
    exact_mod_cast w
  have hp := np.trans_le nh
  change ‖l^(9:ℝ)‖ ≤ fourthConstant/(2*A)*‖(N:ℝ)^δ‖ at sm
  rw [show l^(9:ℝ)=l^(9:ℕ) from Real.rpow_natCast l 9,
    Real.norm_of_nonneg (pow_nonneg lp.le _),Real.norm_of_nonneg (rpow_nonneg np.le _)] at sm
  have less : A*l^9<fourthConstant*h^δ := by
    have m := rpow_le_rpow np.le nh dp.le
    have v := mul_le_mul_of_nonneg_right sm (by positivity : 0≤2*A)
    field_simp [ap.ne'] at v
    nlinarith only [v,mul_le_mul_of_nonneg_left m cpos.le,
      mul_pos ap (pow_pos lp 9)]
  have idn : ((h/(96*l^2))*l/32)*(3*(h/(96*l^2))/4)^4 = fourthConstant*h^5/l^9 := by
    dsimp [fourthConstant]; field_simp [lp.ne']; ring
  change ((h/(96*l^2))*l/32)*(3*(h/(96*l^2))/4)^4 ≤ _ at low
  rw [idn] at low
  apply lt_of_lt_of_le _ low
  apply (div_lt_div_iff₀ (rpow_pos_of_pos hp δ) (pow_pos lp 9)).mpr
  nlinarith only [mul_lt_mul_of_pos_right less (pow_pos hp 5)]

/-- Only the two square-anchored starts and the indicated dyadic widths
are needed. A finite starting point for this conclusion is not supplied. -/
theorem eventual_of_fourth_saving {α δ A : ℝ} (ha : 1/6<α) (ha' : α<1) (dp : 0<δ) (ap : 0<A)
    (bound : ∀ᶠ N : ℕ in atTop, ∀j a:ℕ, (a=N^2 ∨ a=N^2+N) →
      (span N j:ℝ)≤3*(N:ℝ)^α*N →
      let h := (span N j:ℝ)
      localMoment 4 a (span N j) (reach (h/(96*(log N)^2))) ≤ A*h^5/h^δ) :
    ∀ᶠ N : ℕ in atTop, 0<rowPrimes N := by
  filter_upwards [fourth_gap ha ha' dp ap,bound] with N gap upper
  by_contra! empty
  obtain ⟨j,a,start,size,large⟩ := gap (by omega)
  exact large.not_ge (upper j a start size)

#print axioms fourth_gap
#print axioms eventual_of_fourth_saving
end LocalLegendre.BlockTrace.HalfHaar
