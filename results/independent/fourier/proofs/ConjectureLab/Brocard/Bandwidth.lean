module

public import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A half-grid obstruction for interval minorants. The normalization is
f(x) = W(2x), so integer frequencies correspond to angular frequencies
π n for W. No hypothesis on zeta zeros or primes is used. -/

@[expose] public section
namespace ConjectureLab.Brocard.Bandwidth
open Filter Asymptotics
open scoped FourierTransform

theorem sidebands {f : ℝ → ℂ} (hc : Continuous f) {b : ℝ} (hb : 1 < b)
    (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hs : ∀ x : ℝ, 1/2 ≤ |x| → (f x).re ≤ 0)
    (hcut : ∀ n : ℤ, 2 ≤ |n| → 𝓕 f n = 0) :
    (𝓕 f 0).re ≤ (𝓕 f (-1)).re + (𝓕 f 1).re := by
  have hn : ∀ n : ℤ, n ∉ ({-1,0,1} : Finset ℤ) → 𝓕 f n = 0 := by
    intro n h
    apply hcut
    simp at h
    have h1 := le_abs_self n
    have h2 := neg_le_abs n
    omega
  have hF : Summable (fun n : ℤ => 𝓕 f n) := summable_of_ne_finset_zero hn
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc hb hf hF (1/2)
  rw [tsum_eq_sum (f := fun n : ℤ => 𝓕 f n * fourier n ((↑(1/2 : ℝ)) : UnitAddCircle))
    (s := ({-1,0,1} : Finset ℤ)) (fun n h => by rw [hn n h, zero_mul])] at hp
  have h1 : fourier 1 ((↑(1/2 : ℝ)) : UnitAddCircle) = -1 := by
    rw [fourier_coe_apply, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have hm : fourier (-1) ((↑(1/2 : ℝ)) : UnitAddCircle) = -1 := by
    rw [fourier_neg, h1, map_neg, map_one]
  have ht : (∑' n : ℤ, f (1/2 + n)).re ≤ 0 := by
    by_cases h : Summable (fun n : ℤ => f (1/2 + n))
    · rw [Complex.re_tsum h]
      apply tsum_nonpos
      intro n
      apply hs
      rcases le_or_gt 0 n with hn'|hn'
      · have hx : (0:ℝ) ≤ n := by exact_mod_cast hn'
        linarith [le_abs_self ((1:ℝ)/2+n)]
      · have hx : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        linarith [neg_le_abs ((1:ℝ)/2+n)]
    · rw [tsum_eq_zero_of_not_summable h]
      simp
  rw [hp] at ht
  simp only [Finset.sum_insert (by decide : (-1:ℤ) ∉ ({0,1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0:ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
    h1, hm, fourier_zero, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one,
    Complex.add_re, Complex.neg_re] at ht
  linarith

theorem obstruction {f : ℝ → ℂ} (hc : Continuous f) {b : ℝ} (hb : 1 < b)
    (hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (hs : ∀ x : ℝ, 1/2 ≤ |x| → (f x).re ≤ 0)
    (hcut : ∀ t : ℝ, 1 ≤ |t| → 𝓕 f t = 0) :
    (𝓕 f 0).re ≤ 0 := by
  have hh := sidebands hc hb hf hs (fun n hn => hcut _ (by
    rw [← Int.cast_abs]
    exact_mod_cast (show 1 ≤ |n| by omega)))
  rw [hcut (-1) (by norm_num),hcut 1 (by norm_num)] at hh
  simpa using hh

end ConjectureLab.Brocard.Bandwidth
