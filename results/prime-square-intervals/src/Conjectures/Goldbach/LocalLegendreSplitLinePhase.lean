import Conjectures.Goldbach.LocalLegendreSplitLineTone
import Conjectures.Goldbach.LocalLegendreHybridAbel

/-! Extract the exact unsmoothed phase at the square. Abel summation works for positive and negative phase shifts. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
open LocalLegendre.Spectral
namespace LocalLegendre.SplitLine
set_option maxHeartbeats 1100000

open LocalLegendre.Hybrid (spin spin_norm spin_dist partial_sum)

theorem phase_bound {ι : Type*} (h : ι → ℝ) (f : ι → ℂ) (S : Finset ι) {B k K : ℝ}
    (bp : 0≤B) (cp : 0≤K)
    (bound : ∀ i ∈ S, |h i|≤B)
    (test : ∀ s : ℝ, ‖∑ i ∈ S with s≤h i, f i‖ ≤ K) :
    ‖∑ i ∈ S, spin (h i*k)*f i‖ ≤ (1+2*B*|k|)*K := by
  have g := partial_sum h f (fun t => spin (t*k)) (fun t => t*|k| * K)
    S (show -B≤B by linarith) (fun _ _ _ _ h => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg k)) cp)
    (fun i hi => abs_le.mp (bound i hi)) (by
      intro r s _ rs _
      rw [norm_mul]
      apply (mul_le_mul (spin_dist ..) (test s) (norm_nonneg _) (abs_nonneg _)).trans
      rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr rs)]
      exact le_of_eq (by ring))
  have t := test (-B)
  rw [filter_true_of_mem (fun i hi => (abs_le.mp (bound i hi)).1)] at t
  simp only [sub_mul,sum_sub_distrib,←mul_sum] at g
  have b := norm_add_le ((∑ i ∈ S,spin (h i*k)*f i)-spin (-B*k)*∑ i ∈ S,f i)
    (spin (-B*k)*∑ i ∈ S,f i)
  rw [sub_add_cancel,norm_mul,spin_norm,one_mul] at b
  linarith only [g,t,b]

def raw (n : ℕ) (z : ℂ) := (zeroMultiplicity z:ℂ) * spin (z.im*(2*log n))

theorem coeff_raw (rh : RiemannHypothesis) {n : ℕ} (p : 0 < n) {T : ℝ}
    {z : ℂ} (hz : z ∈ nontrivialZerosUpTo T) (v : ℝ) :
    coeff ((n:ℝ)^2) z * Complex.exp (z*v) =
      (↑(exp (v/2)/(n:ℝ)):ℂ) * (spin (z.im*v)*raw n z) := by
  have np : 0 < (n:ℝ) := by positivity
  have eq : z = (1:ℂ)/2+(z.im:ℂ)*Complex.I := by
    conv => lhs; rw [← Complex.re_add_im z,on_line rh hz]
    push_cast
    rfl
  have r : exp (v/2)/(n:ℝ) = exp (v/2-log n) := by rw [Real.exp_sub,Real.exp_log np]
  unfold coeff raw spin
  rw [r,Complex.ofReal_exp,Real.log_pow,Nat.cast_ofNat]
  have h : Complex.exp ((z-1)*↑(2*log n:ℝ)) * Complex.exp (z*v) =
      Complex.exp (↑(v/2-log n:ℝ)) * Complex.exp (↑(z.im*v:ℝ)*Complex.I) *
        Complex.exp (↑(z.im*(2*log n):ℝ)*Complex.I) := by
    simp only [←Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat]
    linear_combination (2*(↑(Real.log (n:ℝ)):ℂ)+v)*eq
  rw [mul_assoc,h]
  ring

def tails (n : ℕ) (S : Finset ℂ) (K : ℝ) :=
  ∀ s : ℝ, ‖∑ z ∈ S with s ≤ z.im, raw n z‖ ≤ K

theorem signal_gap (rh : RiemannHypothesis) {n : ℕ} (p : 0 < n) {T Q K : ℝ}
    (hp : 0 ≤ T) (q : Q ≤ T) (k : 0 ≤ K) (test : tails n (upperZeros T Q) K) (v : ℝ) :
    ‖signal ((n:ℝ)^2) T v-signal ((n:ℝ)^2) Q v‖ ≤
      exp (v/2)/n * ((1+2*T*|v|)*K) := by
  have sub : nontrivialZerosUpTo Q ⊆ nontrivialZerosUpTo T := by
    intro z hz
    obtain ⟨a,b,c,d⟩ := mem_nontrivialZerosUpTo.mp hz
    exact mem_nontrivialZerosUpTo.mpr ⟨a,b,c,d.trans q⟩
  have eq : signal ((n:ℝ)^2) T v-signal ((n:ℝ)^2) Q v =
      (↑(exp (v/2)/(n:ℝ)):ℂ) * ∑ z ∈ upperZeros T Q, spin (z.im*v)*raw n z := by
    unfold signal wave
    rw [←Finset.sum_sdiff sub,add_sub_cancel_right,Finset.mul_sum]
    exact sum_congr rfl fun _ hz => coeff_raw rh p (mem_sdiff.mp hz).1 v
  rw [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact phase_bound Complex.im (raw n) (upperZeros T Q) hp k
    (fun _ hz => (mem_nontrivialZerosUpTo.mp (mem_sdiff.mp hz).1).2.2.2) test

#print axioms coeff_raw
#print axioms signal_gap
end LocalLegendre.SplitLine
