import AnalyticNumberTheory.AnalyticTools.FrequencyKernelMean
import AnalyticNumberTheory.PrimeDistribution.ZeroReciprocalTail
import AnalyticNumberTheory.PrimeDistribution.HuxleyPrimeIntervals
noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000


def wave (S : Finset ℂ) (c : ℂ → ℂ) (t : ℝ) : ℂ :=
  ∑ z ∈ S, c z * Complex.exp (z*t)

theorem wave_cont (S : Finset ℂ) (c : ℂ → ℂ) : Continuous (wave S c) := by
  unfold wave
  fun_prop

private def pair (z w : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(1:ℂ)*t^2 + (z+conj w)*t + 0)

private theorem pair_int (z w : ℂ) : Integrable (pair z w) :=
  integrable_cexp_quadratic (b:=1) (by simp) _ _

private def A : ℝ := ‖(Real.pi:ℂ)^(1/2:ℂ)‖

private theorem pair_bound {z w : ℂ} (hz : 0 < z.re) (hz' : z.re < 1)
    (hw : 0 < w.re) (hw' : w.re < 1) :
    ‖∫ t, pair z w t‖ ≤ (A*Real.exp 1*4) * (1+(z.im-w.im)^2)⁻¹ := by
  unfold pair
  rw [integral_cexp_quadratic (b:=-1) (by norm_num),norm_mul,Complex.norm_exp]
  rw [neg_neg,div_one,show (0:ℂ)-(z+conj w)^2/(4 * -1) = (z+conj w)*(z+conj w)/4 by ring]
  simp only [Complex.div_ofNat_re,Complex.mul_re,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im]
  let u := (z.im-w.im)^2/4
  have hr : ((z.re+w.re)*(z.re+w.re)-(z.im + -w.im)*(z.im + -w.im))/4 ≤ 1-u := by
    dsimp [u]
    nlinarith [mul_nonneg (show 0 ≤ 2-(z.re+w.re) by linarith)
      (show 0 ≤ 2+(z.re+w.re) by linarith)]
  have h : 1+(z.im-w.im)^2 ≤ 4*Real.exp u := by
    have := Real.add_one_le_exp u
    dsimp [u] at *
    linarith
  have hA : 0 ≤ A := norm_nonneg _
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) hA).trans
  rw [Real.exp_sub,←div_eq_mul_inv]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h hA]

private theorem full_bound (S : Finset ℂ) (c : ℂ → ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1) :
    let G := fun t => Real.exp (-t^2) * ‖wave S c t‖^2
    Integrable G ∧ (∫ t, G t) ≤ (A*Real.exp 1*4) *
      ∑ z ∈ S, ∑ w ∈ S, ‖c z‖*‖c w‖*(1+(z.im-w.im)^2)⁻¹ := by
  intro G
  let f (z w : ℂ) (t : ℝ) := (c z * conj (c w)) * pair z w t
  have hi (z w : ℂ) : Integrable (f z w) := (pair_int z w).const_mul _
  have he (t : ℝ) : (G t : ℂ) = ∑ z ∈ S, ∑ w ∈ S, f z w t := by
    have hp : ((‖wave S c t‖^2:ℝ):ℂ) = wave S c t * conj (wave S c t) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    dsimp only [G]
    rw [Complex.ofReal_mul,hp,Complex.ofReal_exp]
    unfold wave
    rw [map_sum,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro z _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro w _
    dsimp only [f,pair]
    rw [map_mul,←Complex.exp_conj]
    simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_neg,Complex.ofReal_pow,
      add_zero,add_mul,Complex.exp_add,neg_one_mul]
    ring
  have hc : Integrable (fun t => (G t : ℂ)) := by
    simp_rw [he]
    exact integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun w _ => hi z w
  refine ⟨by simpa using hc.re,?_⟩
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs,←Complex.norm_real,←integral_complex_ofReal (f:=G)]
  simp_rw [he]
  rw [integral_finsetSum _ (fun z _ => integrable_finsetSum _ (fun w _ => hi z w)),Finset.mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro z hz
  rw [integral_finsetSum _ (fun w _ => hi z w),Finset.mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro w hw
  unfold f
  rw [integral_const_mul,norm_mul,norm_mul,RCLike.norm_conj]
  obtain ⟨hz0,hz1⟩ := hs z hz
  obtain ⟨hw0,hw1⟩ := hs w hw
  exact (mul_le_mul_of_nonneg_left (pair_bound hz0 hz1 hw0 hw1)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)


def coeff (X : ℝ) (z : ℂ) : ℂ :=
  (zeroMultiplicity z : ℂ) * Complex.exp ((z-1) * Real.log X)

def signal (X T : ℝ) := wave (nontrivialZerosUpTo T) (coeff X)

theorem signal_cont (X T : ℝ) : Continuous (signal X T) := wave_cont ..

theorem coeff_norm {X : ℝ} (hX : 0<X) (z : ℂ) :
    ‖coeff X z‖ = (zeroMultiplicity z:ℝ)*X^(z.re-1) := by
  rw [coeff,norm_mul,Complex.norm_natCast,Complex.norm_exp,Real.rpow_def_of_pos hX]
  simp [Complex.mul_re,mul_comm]

private theorem rows :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ z ∈ nontrivialZerosUpTo T,
      ∑ w ∈ nontrivialZerosUpTo T, (zeroMultiplicity w:ℝ)*(1+(z.im-w.im)^2)⁻¹ ≤
        C*Real.log (T+2) := by
  obtain ⟨C,hC,H⟩ := tsum_criticalStripZeros_inv_one_add_sq_le
  refine ⟨C,hC,?_⟩
  intro T _ z hz
  let S := nontrivialZerosUpTo T
  have sub : ∀ w ∈ S, w ∈ CriticalStripZeros := by
    intro w hw
    obtain ⟨hw,h0,h1,_⟩ := mem_nontrivialZerosUpTo.mp hw
    exact mem_criticalStripZeros.mpr ⟨hw,h0,h1⟩
  let Z := S.subtype (· ∈ CriticalStripZeros)
  have he : (∑ w ∈ Z, (zeroMultiplicity (w:ℂ):ℝ)/(1+(z.im-(w:ℂ).im)^2)) =
      ∑ w ∈ S,(zeroMultiplicity w:ℝ)/(1+(z.im-w.im)^2) :=
    Finset.sum_subtype_of_mem (fun w : ℂ => (zeroMultiplicity w:ℝ)/(1+(z.im-w.im)^2)) sub
  simp_rw [←div_eq_mul_inv]
  rw [←he]
  apply ((summable_criticalStripZeros_inv_one_add_sq z.im).sum_le_tsum Z
    (fun w _ => div_nonneg (Nat.cast_nonneg _) (by positivity))).trans
  exact (H z.im).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (add_le_add (mem_nontrivialZerosUpTo.mp hz).2.2.2 le_rfl)) hC.le)

/-- The real parts may differ. Squaring the coefficient changes the base X to X². -/
theorem subset_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ {X T : ℝ}, 0 < X → 2 ≤ T →
    ∀ S : Finset ℂ, S ⊆ nontrivialZerosUpTo T →
    (∫ t in (0:ℝ)..2, ‖wave S (coeff X) t‖^2) ≤ K*Real.log (T+2) *
      ∑ z ∈ S, (zeroMultiplicity z:ℝ)*(X^2)^(z.re-1) := by
  obtain ⟨C,hC,H⟩ := rows
  have hA : 0 ≤ A := norm_nonneg _
  refine ⟨Real.exp 4*((A*Real.exp 1*4+1)*C),by positivity,?_⟩
  intro X T hX hT S incl
  let m (z : ℂ) := (zeroMultiplicity z:ℝ)
  let b (z : ℂ) := X^(z.re-1)
  let k (z w : ℂ) := (1+(z.im-w.im)^2)⁻¹
  let F (t : ℝ) := ‖wave S (coeff X) t‖^2
  let G (t : ℝ) := Real.exp (-t^2)*F t
  have hc : Continuous F := (wave_cont S (coeff X)).norm.pow 2
  obtain ⟨hi,hg⟩ := full_bound S (coeff X) (fun z hz =>
    ⟨(mem_nontrivialZerosUpTo.mp (incl hz)).2.1,(mem_nontrivialZerosUpTo.mp (incl hz)).2.2.1⟩)
  change Integrable G at hi
  have hu : (∫ t in (0:ℝ)..2, F t) ≤ Real.exp 4*∫ t, G t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤2),←integral_const_mul]
    apply (setIntegral_mono_on (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((hi.const_mul _).integrableOn) measurableSet_Ioc ?_).trans
    · exact setIntegral_le_integral (hi.const_mul _) (ae_of_all _ fun t => by
        dsimp [G,F]; positivity)
    · intro t ht
      change F t ≤ Real.exp 4*(Real.exp (-t^2)*F t)
      rw [←mul_assoc,←Real.exp_add]
      exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr (by
        nlinarith [ht.1,ht.2]))
  have hs (z w : ℂ) : k z w = k w z := by
    dsimp only [k]
    rw [show w.im-z.im = -(z.im-w.im) by ring,even_two.neg_pow]
  have h := weighted_kernel_quadratic_le S m b k (fun _ _ => Nat.cast_nonneg _)
    (fun z _ w _ => inv_nonneg.mpr (by positivity)) (fun z _ w _ => hs z w)
  have hb : ∑ z ∈ S, m z*b z^2*(∑ w ∈ S,m w*k z w) ≤
      C*Real.log (T+2) * ∑ z ∈ S, m z*(X^2)^(z.re-1) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro z hz
    have hh : (∑ w ∈ S,m w*k z w) ≤ C*Real.log (T+2) := by
      apply le_trans _ (H hT z (incl hz))
      exact sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)
    apply (mul_le_mul_of_nonneg_left hh
      (mul_nonneg (show 0 ≤ m z from Nat.cast_nonneg _) (sq_nonneg (b z)))).trans_eq
    have he : b z^2 = (X^2)^(z.re-1) := by
      unfold b
      rw [←Real.rpow_natCast_mul hX.le,←Real.rpow_mul_natCast hX.le,mul_comm (z.re-1)]
    rw [he,mul_comm]
  simp_rw [coeff_norm hX] at hg
  have hp := hg.trans (mul_le_mul_of_nonneg_left (h.trans hb)
    (show 0 ≤ A * Real.exp 1 * 4 by positivity))
  apply hu.trans
  apply (mul_le_mul_of_nonneg_left hp (Real.exp_pos 4).le).trans
  rw [show Real.exp 4 * ((A * Real.exp 1 * 4 + 1) * C) * Real.log (T + 2) *
      (∑ z ∈ S, m z*(X^2)^(z.re-1)) =
      Real.exp 4 * ((A * Real.exp 1 * 4 + 1) * (C*Real.log (T+2) *
      ∑ z ∈ S, m z*(X^2)^(z.re-1))) by ring]
  have hl := Real.log_nonneg (show 1 ≤ T+2 by linarith)
  dsimp only [m]
  gcongr
  linarith

theorem signal_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ {X T : ℝ}, 0 < X → 2 ≤ T →
    (∫ t in (0:ℝ)..2, ‖signal X T t‖^2) ≤ K*Real.log (T+2) *
      ∑ z ∈ nontrivialZerosUpTo T, (zeroMultiplicity z:ℝ)*(X^2)^(z.re-1) := by
  obtain ⟨K,hK,H⟩ := subset_energy
  exact ⟨K,hK,fun hx ht => H hx ht _ (Finset.Subset.refl _)⟩

end LocalLegendre.Spectral
