import Conjectures.Goldbach.LocalLegendreSpectralVariation
import Conjectures.Goldbach.LocalLegendreLocalResidue

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open LocalResidue Real
open scoped ArithmeticFunction.vonMangoldt

/-- Uniform cost of removing all proper prime powers in the row. -/
theorem proper_power_cost {n : ℕ} (hn : 2≤n) :
    pp ((n:ℝ)^2+2*n) - pp ((n:ℝ)^2) ≤ (32/log 2)*(log n)^2 := by
  let U := (n+1)^2
  let K := Nat.log 2 U+1
  let F := ((Ioc (n^2) (n^2+2*n)).filter (fun m => ¬m.Prime)).filter (fun m => Λ m ≠ 0)
  have high : (n+1)^2 ≤ 2^K := (Nat.lt_pow_succ_log_self (by decide : 1<2) U).le
  have sub : F ⊆ powers n K := by
    intro m hm
    obtain ⟨hw,hh⟩ := mem_filter.mp hm
    obtain ⟨hw,hp⟩ := mem_filter.mp hw
    have one := isPrimePow_iff_card_primeFactors_eq_one.mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hh)
    exact power_mem_of_single_factor high hw one hp
  have split := sum_Ioc_consecutive (fun m : ℕ => if ¬m.Prime then Λ m else 0)
    (Nat.zero_le (n^2)) (Nat.le_add_right (n^2) (2*n))
  have eq : pp ((n:ℝ)^2+2*n) - pp ((n:ℝ)^2) =
      ∑ m ∈ F, Λ m := by
    have hcast : (n:ℝ)^2+2*n = ↑(n^2+2*n:ℕ) := by push_cast; rfl
    unfold pp
    rw [hcast,show (n:ℝ)^2 = ↑(n^2:ℕ) by push_cast; rfl,Chebyshev.psi_sub_theta_eq_sum_not_prime,
      Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,Nat.floor_natCast]
    simp_rw [←Finset.sum_filter] at split
    rw [←split,add_sub_cancel_left]
    exact (sum_filter_ne_zero ..).symm
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) h2
  have ln : 0 < log n := lp.trans_le hl
  have hu : (U:ℝ) ≤ (n:ℝ)^4 := by
    unfold U
    push_cast
    rw [show (n:ℝ)^4 = ((n:ℝ)^2)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hlog : log U ≤ 4*log n := by
    have h := Real.log_le_log (by unfold U; positivity : (0:ℝ)<U) hu
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hk : (K:ℝ)*log 2 ≤ 8*log n := by
    have p := Nat.pow_log_le_self 2 (show U ≠ 0 by unfold U; positivity)
    have h := Real.log_le_log (by positivity : 0<(2:ℝ)^Nat.log 2 U)
      (show (2:ℝ)^Nat.log 2 U ≤ (U:ℝ) by exact_mod_cast p)
    rw [Real.log_pow] at h
    unfold K
    push_cast
    linarith
  rw [eq]
  calc
    _ ≤ ∑ _m ∈ F, 4*log n := by
      apply sum_le_sum
      intro m hm
      obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).1).1
      have h : m ≤ U := by unfold U; nlinarith
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast h)).trans hlog)
    _ ≤ (K:ℝ)*(4*log n) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card sub).trans
        (powers_small n K))) (by positivity)
    _ ≤ _ := by
      field_simp
      linarith


/-- With no primes, even the full Mangoldt mass is supported on the short
list of proper powers, one candidate for each exponent. -/
theorem empty_power_cost {n : ℕ} (hn : 2≤n)
    (hem : ¬∃ p : ℕ, p.Prime ∧ n^2<p ∧ p<(n+1)^2) :
    Chebyshev.psi ((n:ℝ)^2+2*n) - Chebyshev.psi ((n:ℝ)^2) ≤
      (32/log 2)*(log n)^2 := by
  have eq : Chebyshev.theta ((n:ℝ)^2+2*n) = Chebyshev.theta ((n:ℝ)^2) := by
    rw [show (n:ℝ)^2+2*n = ↑(n^2+2*n:ℕ) by push_cast; rfl,
      show (n:ℝ)^2 = ↑(n^2:ℕ) by push_cast; rfl,Chebyshev.theta_eq_sum_primesLE_log,
      Chebyshev.theta_eq_sum_primesLE_log]
    congr 1
    ext p
    rw [Nat.mem_primesLE,Nat.mem_primesLE]
    constructor
    · rintro ⟨h,hp⟩
      exact ⟨le_of_not_gt fun l => hem ⟨p,hp,l,by nlinarith⟩,hp⟩
    · rintro ⟨h,hp⟩
      exact ⟨by omega,hp⟩
  have h := proper_power_cost hn
  unfold pp at h
  linarith only [eq,h]

def zeroPath (n : ℕ) (T x : ℝ) : ℂ :=
  (((n:ℝ)^2:ℝ):ℂ)*primitive ((n:ℝ)^2) T (shift ((n:ℝ)^2) x)

theorem path_remainder :
    ∃ D : ℝ, 0<D ∧ ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ, 2 ≤ T → T ≤ (n:ℝ)^2 →
      ∀ u : ℝ, (n:ℝ)^2 ≤ u → u ≤ (n:ℝ)^2+2*n →
      ‖remZ ((n:ℝ)^2) T u‖ ≤ D*(40*((n:ℝ)^2/T*(log n)^2)) := by
  obtain ⟨D,hD,H⟩ := explicit_formula_psi
  refine ⟨D,hD,?_⟩
  intro n hn T ht ht'
  have l2 : 1/2 < log 2 := by linarith [Real.log_two_gt_d9]
  have hr : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have tp : 0 < T := by linarith
  have hl : 1/2 ≤ log n := l2.le.trans (Real.log_le_log (by norm_num) hr)
  have lp : 0 < log n := by linarith
  let X := (n:ℝ)^2
  let Q := X/T*(log n)^2
  have hq : (log n)^2 ≤ Q :=
    le_mul_of_one_le_left (sq_nonneg _) ((one_le_div tp).mpr ht')
  have he (u : ℝ) (hu : X ≤ u) (hv : u ≤ X+2*n) :
      ‖remZ X T u‖ ≤ D*(40*Q) := by
    have h2 : 2 ≤ u := ht.trans (ht'.trans hu)
    have up : 0<u := by linarith
    have bound : u ≤ 2*X := by dsimp only [X] at *; nlinarith
    have logu : log u ≤ 4*log n := by
      have h4 : u ≤ (n:ℝ)^4 := by
        apply bound.trans
        dsimp only [X]
        nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (show 0 ≤ (n:ℝ)^2-2 by nlinarith)]
      have hh := Real.log_le_log up h4
      rw [Real.log_pow] at hh
      norm_num at hh
      exact hh
    rw [remZ,primitive_eq (by unfold X; positivity) up]
    apply (H u T h2 ht (ht'.trans hu)).trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    have hs := div_le_div_of_nonneg_right (mul_le_mul bound
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) logu 2)
      (sq_nonneg _) (by unfold X; positivity)) tp.le
    have hu' : log u ≤ 8*Q := by nlinarith only [hl,logu,hq,mul_nonneg lp.le (show 0 ≤ log n - 1/2 by linarith)]
    dsimp only [Q] at *
    simp only [div_eq_mul_inv] at hs hu' ⊢
    linarith only [hs,hu']
  exact he

/-- An empty row forces a signed complex increment for every pair of
endpoints, at every admissible truncation height simultaneously. -/
theorem forced_path :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2 ≤ n →
    (¬∃ p : ℕ, p.Prime ∧ n^2<p ∧ p<(n+1)^2) →
    ∀ T x y : ℝ, 2 ≤ T → T ≤ (n:ℝ)^2 →
    (n:ℝ)^2 ≤ x → x ≤ y → y ≤ (n:ℝ)^2+2*n →
    ‖zeroPath n T y-zeroPath n T x-((y-x:ℝ):ℂ)‖ ≤
      C*((n:ℝ)^2/T)*(log n)^2 := by
  obtain ⟨D,hD,H⟩ := path_remainder
  have l2 : 1/2 < log 2 := by linarith [Real.log_two_gt_d9]
  have l2p : 0 < log 2 := by linarith
  refine ⟨2*40*D+32/log 2,by positivity,?_⟩
  intro n hn hem T x y ht ht' hx hxy hy
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have tp : 0 < T := by linarith
  let X := (n:ℝ)^2
  let Q := X/T*(log n)^2
  have hq : (log n)^2 ≤ Q :=
    le_mul_of_one_le_left (sq_nonneg _) ((one_le_div tp).mpr ht')
  have he := H n hn T ht ht'
  have hp : Chebyshev.psi y-Chebyshev.psi x ≤ (32/log 2)*Q := by
    have hh := empty_power_cost hn hem
    have hq' := mul_le_mul_of_nonneg_left hq (by positivity : 0≤32/log 2)
    linarith only [hq',hh,Chebyshev.psi_mono hy,Chebyshev.psi_mono hx]
  have eq : zeroPath n T y-zeroPath n T x-((y-x:ℝ):ℂ) =
      remZ X T y-remZ X T x-((Chebyshev.psi y-Chebyshev.psi x:ℝ):ℂ) := by
    unfold zeroPath remZ
    dsimp only [X]
    push_cast
    ring
  rw [eq]
  apply (norm_sub_le ..).trans
  rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (Chebyshev.psi_mono hxy))]
  apply (add_le_add ((norm_sub_le ..).trans (add_le_add
    (he y (hx.trans hxy) hy) (he x hx (hxy.trans hy)))) hp).trans_eq
  unfold Q X
  ring

#print axioms forced_path

end LocalLegendre.Spectral
