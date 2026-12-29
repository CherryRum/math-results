import RunCloveSign
import PrimeGaps07998.AngularTrace

/-! The diagonal has coefficient m(0); the contribution away from the
diagonal is only O(1/T) for shifts in any bounded range. -/
noncomputable section
namespace LocalLegendre.RunClove
open Finset Filter MeasureTheory PrimeGaps
open scoped Topology Classical ContDiff ComplexConjugate Real ArithmeticFunction
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {m : ℝ → ℂ} {T D E c h : ℝ} {S : Finset ℕ} {b x : ℕ → ℝ}
open PrimeGaps.PositiveSide
variable {k : ℝ → ℂ}


theorem angular_bound (hm : Test m) (ht : 1 ≤ T) (hp : positive (dilate m T))
    {L : ℝ} (hl : 0 ≤ L) (hb : ∀ t, |gammaWeight t| ≤ qWeight L T t) :
    (arch (dilate m T)).re ≤ L * (m 0).re - (deriv (deriv m) 0).re := by
  have p : 0 < T := by linarith
  have g := angular_mono (fun r => ((hm.scale p).shift r).weighted_int gammaControl.1 hb)
    (fun r => ((hm.scale p).shift r).weighted_q hl T)
    (fun t => (le_abs_self _).trans (hb t)) (fun t => (hp t).2) 1 (fun _ => 1)
  simp only [pairTerms,Icc_self,sum_singleton,shiftLog,sub_self,amp,Nat.cast_one,Real.sqrt_one,
    div_one,Complex.ofReal_one,one_mul,hm.shifted_q p,angular_gamma] at g
  have h : translate (dilate m T) 0 = dilate m T := by funext u; simp [translate]
  simpa only [h,dilate,mul_zero,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] using g

theorem diagonal (hm : Test m) (p : ∀ u, 0 ≤ (m u).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → positive (dilate m T) →
      readout (dilate m T) 0 ≤ (m 0).re * Real.log T + C := by
  obtain ⟨_,L,h,g⟩ := gammaControl
  refine ⟨2*poleCost m + L*(m 0).re + |(deriv (deriv m) 0).re| + 1,?_,?_⟩
  · have l := poleCost_pos m
    have j := p 0
    positivity
  intro T ht hp
  have y := angular_bound hm ht hp (add_nonneg (Real.log_nonneg ht) h) (g T ht)
  have q : translate (dilate m T) (-0) = dilate m T := by funext u; simp [translate]
  have f := prime_sign (k:=dilate m T) (fun _ => p _)
  have l := (Complex.re_le_norm _).trans (hm.pole_bound ht (by norm_num : ‖Complex.I/2‖ ≤ 1))
  have r := (Complex.re_le_norm _).trans (hm.pole_bound ht (by norm_num : ‖-Complex.I/2‖ ≤ 1))
  have e := div_le_self (poleCost_pos m) ht
  unfold arch at y
  rw [readout,q,weilRHS,Complex.add_re,Complex.sub_re,Complex.add_re]
  linarith only [l,r,e,f,y,neg_le_abs (deriv (deriv m) 0).re]

theorem off_bound (hr : RealWeil) (hm : Test m) (ht : 1 ≤ T)
    (hp : positive (dilate m T)) (p : ∀ u, 0 ≤ (m u).re)
    (endpt : ∀ u, 1 ≤ |u| → m u = 0) (left : 1 ≤ T*|h|) :
    readout (dilate m T) h ≤ 2*poleCost m*Real.exp |h|/T := by
  have e : readout (dilate m T) |h| = readout (dilate m T) h := by
    rcases le_total 0 h with g|g
    · rw [abs_of_nonneg g]
    rw [abs_of_nonpos g,reflected hr (hm.scale (by linarith)) hp]
  rw [← e]
  simpa only [abs_abs] using positive_shift hm ht p endpt left

#print axioms angular_bound
#print axioms diagonal
#print axioms off_bound
end LocalLegendre.RunClove
