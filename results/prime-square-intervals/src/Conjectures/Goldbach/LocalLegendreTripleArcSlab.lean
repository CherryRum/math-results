import Conjectures.Goldbach.LocalLegendreSplitLineMaximal
import Conjectures.Goldbach.LocalLegendreLocalityScale
import Conjectures.Goldbach.LocalLegendreAmplifyMass
import AnalyticNumberTheory.RiemannZeta.HadamardProduct
import AnalyticNumberTheory.PrimeDistribution.ExplicitFormula

/- Local packaging change: narrow imports only. The proof bodies below are unchanged. -/

/-! Bound the entire omitted layer in terms of its width using unit translates of the Poisson kernel. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
open LocalLegendre.Spectral
namespace LocalLegendre.SplitLine.Triple.Arc
set_option maxHeartbeats 2500000

def poissonWeight (T : ℝ) (z : ℂ) := (zeroMultiplicity z:ℝ)/(1+(T-z.im)^2)

theorem slab_price : ∃ C : ℝ, 0 < C ∧ ∀ {H T : ℝ} {S : Finset ℂ},
    |T| ≤ H → S ⊆ nontrivialZerosUpTo H →
      ∑ z ∈ S, poissonWeight T z ≤ C*log (H+2) := by
  obtain ⟨C,c,h⟩ := tsum_criticalStripZeros_inv_one_add_sq_le
  refine ⟨C,c,?_⟩
  intro H T S t s
  unfold poissonWeight
  have sub : ∀ z ∈ S, z ∈ CriticalStripZeros := by
    intro z hz
    obtain ⟨a,b,d,_⟩ := mem_nontrivialZerosUpTo.mp (s hz)
    exact mem_criticalStripZeros.mpr ⟨a,b,d⟩
  let Z := S.subtype (· ∈ CriticalStripZeros)
  have he : (∑ z ∈ Z, (zeroMultiplicity (z:ℂ):ℝ)/(1+(T-(z:ℂ).im)^2)) =
      ∑ z ∈ S, (zeroMultiplicity z:ℝ)/(1+(T-z.im)^2) :=
    Finset.sum_subtype_of_mem (fun z : ℂ => (zeroMultiplicity z:ℝ)/(1+(T-z.im)^2)) sub
  rw [←he]
  apply ((summable_criticalStripZeros_inv_one_add_sq T).sum_le_tsum Z
    (fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity))).trans
  apply (h T).trans
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) c.le

theorem hit_slab {H L : ℝ} (z : ℂ) (l : L ≤ |z.im|) (r : |z.im| ≤ H) :
    (zeroMultiplicity z:ℝ) ≤
      ∑ k ∈ range (⌊H-L⌋₊+1), 2*(poissonWeight (L+k) z+poissonWeight (-(L+k)) z) := by
  let k := ⌊|z.im|-L⌋₊
  have i : k ∈ range (⌊H-L⌋₊+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (sub_le_sub_right r L)))
  have p := Nat.floor_le (sub_nonneg.mpr l)
  have q := Nat.lt_floor_add_one (|z.im|-L)
  have d : (L+k-|z.im|)^2 ≤ 1 := by
    apply (sq_le_sq' _ _).trans_eq (by norm_num : (1:ℝ)^2 = 1) <;> unfold k <;> linarith
  have w : (zeroMultiplicity z:ℝ) ≤ 2*((zeroMultiplicity z:ℝ)/(1+(L+k-|z.im|)^2)) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) (zeroMultiplicity z))]
  apply le_trans _ (single_le_sum (f:=fun j : ℕ => 2*(poissonWeight (L+j) z+poissonWeight (-(L+j)) z))
    (fun _ _ => by unfold poissonWeight;positivity) i)
  unfold poissonWeight
  rcases le_total 0 z.im with t|t
  · rw [abs_of_nonneg t] at w
    exact w.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))
  · rw [abs_of_nonpos t,show L+k- -z.im = -(-(L+k)-z.im) by ring,neg_sq] at w
    exact w.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num))

theorem slab_mass : ∃ C : ℝ, 0 < C ∧ ∀ {L H : ℝ} {S : Finset ℂ},
    0 ≤ L → L ≤ H → S ⊆ nontrivialZerosUpTo H → (∀ z ∈ S, L ≤ |z.im|) →
    SplitLine.mass S ≤ C*(H-L+1)*log (H+2) := by
  obtain ⟨C,c,h⟩ := slab_price
  refine ⟨4*C,by positivity,?_⟩
  intro L H S l r sub tall
  have p : 0 ≤ log (H+2) := Real.log_nonneg (by linarith)
  let I := range (⌊H-L⌋₊+1)
  have k (i : ℕ) (hi : i ∈ I) :
      ∑ z ∈ S, 2*(poissonWeight (L+i) z+poissonWeight (-(L+i)) z) ≤ 4*C*log (H+2) := by
    have a : (i:ℝ) ≤ H-L :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans (Nat.floor_le (sub_nonneg.mpr r))
    have u : |L+i| ≤ H := by rw [abs_of_nonneg (by positivity)]; linarith
    rw [←Finset.mul_sum,sum_add_distrib]
    linarith only [h u sub,h (by rw [abs_neg];exact u : |-(L+i)| ≤ H) sub]
  apply le_trans (sum_le_sum (fun z hz => hit_slab z (tall z hz)
    (mem_nontrivialZerosUpTo.mp (sub hz)).2.2.2))
  rw [sum_comm]
  apply (sum_le_sum k).trans
  rw [sum_const,nsmul_eq_mul]
  unfold I
  rw [card_range,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_right (Nat.floor_le (sub_nonneg.mpr r))
    (by positivity : 0 ≤ C*log (H+2))]

#print axioms slab_price
#print axioms hit_slab
#print axioms slab_mass
end LocalLegendre.SplitLine.Triple.Arc
