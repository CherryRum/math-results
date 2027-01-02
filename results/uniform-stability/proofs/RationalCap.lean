import Stability
import Mathlib.Analysis.Real.Pi.Bounds
open Real Set MeasureTheory
open scoped FourierTransform
namespace ConjectureLab.Brocard.Spill
noncomputable section
set_option maxHeartbeats 1600000

/-- A lower bound for sin(2πd) involving rational arithmetic only. -/
def safeSine (d : ℝ) :=
  let u := min d (1/2-d)
  let y := 2*3.141592*u
  let z := 3.141593*(1/2-2*u)
  max (y-y^3/6) (1-z^2/2)

def safeBudget (d ε : ℝ) :=
  ε^2 * (safeSine d)^3 / (12*3.141593*(1+safeSine d*ε))

variable {f : ℝ → ℂ} {d ε : ℝ}

lemma safeSine_bounds (hd : 0 < d) (hu : d < 1/2) :
    0 < safeSine d ∧ safeSine d ≤ sin (2*π*d) := by
  let u := min d (1/2-d)
  let y := 2*3.141592*u
  let z := 3.141593*(1/2-2*u)
  have lo : 0 < u := lt_min hd (by linarith)
  have hi : u ≤ 1/4 := by
    unfold u
    rcases le_total d (1/2-d) with p|p
    · rw [min_eq_left p]; linarith
    · rw [min_eq_right p]; linarith
  have flip : sin (2*π*u) = sin (2*π*d) := by
    unfold u
    rcases le_total d (1/2-d) with v|v
    · rw [min_eq_left v]
    rw [min_eq_right v,show 2*π*(1/2-d) = π-2*π*d by ring,sin_pi_sub]
  have yl : 0 < y := by unfold y; positivity
  have yh : y ≤ 2*π*u := by unfold y; nlinarith [pi_gt_d6]
  have hh : 2*π*u ≤ π/2 := by nlinarith [pi_pos]
  have yh' : y ≤ 2 := by unfold y; linarith
  change 0 < max (y-y^3/6) (1-z^2/2) ∧ max (y-y^3/6) (1-z^2/2) ≤ _
  constructor
  · apply lt_max_of_lt_left
    have small : y^2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right small yl.le]
  rw [← flip]
  apply max_le
  · exact (sin_ge_sub_cube yl.le).trans (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos]) hh yh)
  · have zh : π/2-2*π*u ≤ z := by
      unfold z
      linarith [mul_le_mul_of_nonneg_right pi_lt_d6.le (show 0 ≤ 1/2-2*u by linarith)]
    have gap := cosineGap (π/2-2*π*u)
    rw [cos_pi_div_two_sub] at gap
    nlinarith [sq_le_sq₀ (sub_nonneg.mpr hh) ((sub_nonneg.mpr hh).trans zh) |>.mpr zh]

lemma safeBudget_le (hd : 0 < d) (hu : d < 1/2) (he : 0 < ε) :
    safeBudget d ε ≤ allowance d ε := by
  let s := sin (2*π*d)
  let r := safeSine d
  obtain ⟨rp,rs⟩ := safeSine_bounds hd hu
  have hp : 0 < r := rp
  have hs : 0 < s := rp.trans_le rs
  have hr : r ≤ s := rs
  have p2 := pow_le_pow_left₀ hp.le hr 2
  have p3 := pow_le_pow_left₀ hp.le hr 3
  have w : r^3*(1+s*ε) ≤ s^3*(1+r*ε) := by
    linarith only [p3,mul_le_mul_of_nonneg_right p2 (show 0 ≤ r*s*ε by positivity)]
  change ε^2*r^3/(12*3.141593*(1+r*ε)) ≤ ε^2*s^3/(12*π*(1+s*ε))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have c := mul_le_mul pi_lt_d6.le w (by positivity) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left c (sq_nonneg ε)]

theorem rationalCertificate (F : UnitBand f) (hd : 0 < d) (hu : d < 1/2)
    (he : 0 < ε) (budget : outerMass d f ≤ 1-2*d + safeBudget d ε) :
    (∀ t : ℝ, ‖𝓕 f t - (𝓕 (window d) t) / ↑(sin (2*π*d))‖ ≤ ε) ∧
    (∀ x : ℝ, ‖f x - window d x / ↑(sin (2*π*d))‖ ≤ 2*ε) := by
  apply uniformStability F hd hu he
  unfold excess
  linarith only [budget,safeBudget_le hd hu he]

theorem quarterExample (F : UnitBand f) (budget : outerMass (1/4) f ≤ 0.500001) :
    (∀ t : ℝ, ‖𝓕 f t - 𝓕 (window (1/4)) t‖ ≤ 1/160) ∧
    (∀ x : ℝ, ‖f x - window (1/4) x‖ ≤ 1/80) := by
  have e := rationalCertificate F (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    (by norm_num : (0:ℝ) < 1/160) (by
      apply budget.trans
      norm_num [safeBudget,safeSine,min_def,max_def])
  rw [show 2*π*(1/4) = π/2 by ring,sin_pi_div_two,Complex.ofReal_one] at e
  simpa only [div_one,show (2:ℝ)*(1/160)=1/80 by norm_num] using e

#print axioms rationalCertificate
#print axioms quarterExample
end
end ConjectureLab.Brocard.Spill
