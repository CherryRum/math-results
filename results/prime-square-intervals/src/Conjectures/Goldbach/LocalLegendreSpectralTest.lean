import Conjectures.Goldbach.LocalLegendreSpectralProfile
import Conjectures.Goldbach.LocalLegendreSpectralSquares

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

def row (n : ℕ) := Set.Icc ((n:ℝ)^2) ((n:ℝ)^2+2*n)
def coordinate (n : ℕ) (x : ℝ) := (n:ℝ)*log (x/(n:ℝ)^2)
def test (n : ℕ) (e x : ℝ) := reading n e (coordinate n x)
def finish (n : ℕ) := (n:ℝ)^2+2*n
def population (n : ℕ) := primePi (finish n) - primePi ((n:ℝ)^2)

theorem coordinate_spec {n : ℕ} (np : 0<(n:ℝ)) {x : ℝ} (hx : x ∈ row n) :
    coordinate n x ∈ domain n ∧ position n (coordinate n x) = x := by
  obtain ⟨a,b⟩ := hx
  have xp : 0<x := lt_of_lt_of_le (by positivity) a
  have p := div_pos xp (sq_pos_of_pos np)
  have eq : position n (coordinate n x) = x := by
    rw [position,coordinate,mul_div_cancel_left₀ _ np.ne',Real.exp_log p,
      mul_div_cancel₀ _ (by positivity)]
  refine ⟨⟨mul_nonneg np.le (Real.log_nonneg ((one_le_div (by positivity)).mpr a)),?_,
    eq.le.trans b⟩,eq⟩
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos p) np.le).trans
  field_simp
  linarith only [b]

theorem finish_mem (n : ℕ) : finish n ∈ row n :=
  ⟨le_add_of_nonneg_right (by positivity),le_rfl⟩

theorem uniform_test {e : ℝ} (he : 0<e) (he' : e≤1/100) :
    ∃ A : ℝ, 0<A ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ row n,
      |test n e x - (Chebyshev.theta x-Chebyshev.theta ((n:ℝ)^2))/(n:ℝ)| ≤ A/(log n)^2 := by
  obtain ⟨A,hA,H⟩ := reading_precision he he'
  refine ⟨A,hA,?_⟩
  filter_upwards [H,eventually_gt_atTop (0:ℕ)] with n h hn
  intro x hx
  obtain ⟨hu,hy⟩ := coordinate_spec (by exact_mod_cast hn) hx
  have hh := h _ hu
  rw [thetaPart,hy] at hh
  exact hh

theorem near_mono {e : ℝ} (he : 0<e) (he' : e≤1/100) :
    ∃ A : ℝ, 0<A ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ row n, ∀ y ∈ row n,
      x ≤ y → test n e x ≤ test n e y + A/(log n)^2 := by
  obtain ⟨A,hA,H⟩ := uniform_test he he'
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [H] with n h
  intro x hx y hy hxy
  have hp := div_le_div_of_nonneg_right (sub_le_sub (Chebyshev.theta_mono hxy)
    (le_refl (Chebyshev.theta ((n:ℝ)^2)))) (Nat.cast_nonneg (α:=ℝ) n)
  rw [mul_div_assoc]
  linarith only [(abs_le.mp (h x hx)).2,(abs_le.mp (h y hy)).1,hp]

theorem population_comparison {n : ℕ} (hn : 2≤(n:ℝ)) :
    2*log n*population n ≤ Chebyshev.theta (finish n)-Chebyshev.theta ((n:ℝ)^2) ∧
    Chebyshev.theta (finish n)-Chebyshev.theta ((n:ℝ)^2) ≤ 4*log n*population n := by
  have np : 0<(n:ℝ) := by linarith
  have hx : (n:ℝ)^2 ≤ finish n := (finish_mem n).1
  have pp : 0≤population n := sub_nonneg.mpr (primePi_mono hx)
  obtain ⟨a,b⟩ := theta_interval_primePi_comparison (sq_pos_of_pos np) hx
  rw [Real.log_pow] at a
  norm_num at a
  have hb : log (finish n) ≤ 4*log n := by
    have h4 : finish n ≤ (n:ℝ)^4 := by
      unfold finish
      nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (show 0 ≤ (n:ℝ)^2-2 by nlinarith)]
    have h := Real.log_le_log ((sq_pos_of_pos np).trans_le hx) h4
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  unfold population at *
  constructor
  · linarith only [a]
  · linarith only [b,mul_le_mul_of_nonneg_left hb pp]

/-- A threshold test at any prefix implies many primes in the row.
Conversely, many primes force the endpoint alone to pass the same test. -/
theorem test_scale {e : ℝ} (he : 0<e) (he' : e≤1/100) :
    ∀ᶠ n : ℕ in atTop,
      ((n:ℝ)/(log n)^2 ≤ population n → 1/log n < test n e (finish n)) ∧
      ((∃ x ∈ row n, 1/log n < test n e x) →
        (n:ℝ)/(8*(log n)^2) < population n ∧
          ∃ p : ℕ, p.Prime ∧ n^2<p ∧ p<(n+1)^2) := by
  obtain ⟨A,hA,H⟩ := uniform_test he he'
  filter_upwards [H,eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop (2*A)]
    with n h hn hl
  have h2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  change 2*A < log n at hl
  have lp : 0<log n := by linarith
  have err : A/(log n)^2 < 1/(2*log n) := by
    field_simp
    linarith
  obtain ⟨lo,hi⟩ := population_comparison h2
  constructor
  · intro hp
    have hh := (abs_le.mp (h _ (finish_mem n))).1
    have hr : 2/log n ≤ (Chebyshev.theta (finish n)-Chebyshev.theta ((n:ℝ)^2))/(n:ℝ) := by
      apply (le_div_iff₀ np).mpr
      apply le_trans _ lo
      apply le_trans _ (mul_le_mul_of_nonneg_left hp (by positivity : 0≤2*log n))
      field_simp
      exact le_rfl
    have eq : 2/log n = 2*(1/log n) := by ring
    have eq' : 1/log n = 2*(1/(2*log n)) := by field_simp
    linarith only [eq,eq',hh,hr,err,show 0<1/log n by positivity]
  · rintro ⟨x,hx,hs⟩
    have hh := (abs_le.mp (h x hx)).2
    have hr : 1/(2*log n) < (Chebyshev.theta x-Chebyshev.theta ((n:ℝ)^2))/(n:ℝ) := by
      have eq : 1/log n = 2*(1/(2*log n)) := by field_simp
      linarith only [hs,hh,err,eq]
    have pos := (div_lt_div_iff₀ (by positivity : 0<2*log n) np).mp hr
    have hm : Chebyshev.theta x ≤ Chebyshev.theta (finish n) := Chebyshev.theta_mono hx.2
    have hp := (sub_le_sub hm (le_refl (Chebyshev.theta ((n:ℝ)^2)))).trans hi
    constructor
    · apply (div_lt_iff₀ (by positivity : 0<8*(log n)^2)).mpr
      linarith only [pos,mul_le_mul_of_nonneg_right hp lp.le]
    · have hx' : Chebyshev.theta ((n:ℝ)^2) < Chebyshev.theta x :=
        sub_pos.mp (pos_of_mul_pos_left (by linarith only [pos,np] :
          0 < (Chebyshev.theta x-Chebyshev.theta ((n:ℝ)^2))*(2*log n)) (by positivity))
      obtain ⟨p,prime,l,u⟩ := prime_of_increase (sq_pos_of_pos np) hx.1 hx'
      have upper : (p:ℝ) ≤ (n:ℝ)^2+2*n := u.trans hx.2
      have high : p ≤ n^2+2*n := by exact_mod_cast upper
      exact ⟨p,prime,by exact_mod_cast l,by nlinarith⟩

#print axioms near_mono
#print axioms test_scale

end LocalLegendre.Spectral
