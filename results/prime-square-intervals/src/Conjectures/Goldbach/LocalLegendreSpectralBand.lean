import Conjectures.Goldbach.LocalLegendreSpectralEmpty
import Conjectures.Goldbach.LocalLegendreSpectralSaving

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

def packet (n : ℕ) (τ T x y : ℝ) : ℂ :=
  let L := ((n:ℝ)^2)^τ
  (zeroPath n T y - zeroPath n T x) - (zeroPath n L y - zeroPath n L x)

theorem low_increment {n : ℕ} (hn : 0 < (n:ℝ)) {x y : ℝ} (hx : (n:ℝ)^2 ≤ x)
    (hy : x ≤ y) (L : ℝ) :
    ‖zeroPath n L y-zeroPath n L x‖ ≤
      (y-x)*∑ z ∈ nontrivialZerosUpTo L,(zeroMultiplicity z:ℝ)*((n:ℝ)^2)^(z.re-1) := by
  have xp : 0<(n:ℝ)^2 := by positivity
  have x0 := xp.trans_le hx
  have y0 := x0.trans_le hy
  rw [zeroPath,zeroPath,primitive_eq xp y0,primitive_eq xp x0,←sum_sub_distrib,Finset.mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro z hz
  obtain ⟨_,h0,h1,_⟩ := mem_nontrivialZerosUpTo.mp hz
  have hh := short_interval_cpow_bound x0 (sub_nonneg.mpr hy) h0 h1
  rw [add_sub_cancel] at hh
  have hw := hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos xp hx (show z.re-1 ≤ 0 by linarith)) (sub_nonneg.mpr hy))
  rw [←mul_sub,norm_mul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans_eq (by ring)

/-- If the row were empty, the same sharply truncated band must track a
straight line over every sufficiently long subinterval, with either endpoint
chosen freely. Neither RH nor any assumptions about the exceptional set. -/
theorem forced_band {τ : ℝ} (ht : 0<τ) (hu : τ<5/12) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    (¬∃ p : ℕ, p.Prime ∧ n^2<p ∧ p<(n+1)^2) →
    ∀ T x y : ℝ, 2 ≤ T → T ≤ (n:ℝ)^2 →
    (n:ℝ)^2 ≤ x → x ≤ y → y ≤ (n:ℝ)^2+2*n →
    (n:ℝ)^2*(log n)^(a+3) ≤ T*(y-x) →
    (log n)^a * ‖packet n τ T x y-((y-x:ℝ):ℂ)‖ ≤ y-x := by
  obtain ⟨C,hC,H⟩ := forced_path
  have gn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have gx := (tendsto_pow_atTop (by decide : 2≠(0:ℕ))).comp gn
  filter_upwards [gx.eventually (mass_saving ht hu (a+1)),
    (Real.tendsto_log_atTop.comp gn).eventually_ge_atTop (2*C+2),
    eventually_ge_atTop (2:ℕ)] with n hmass hlog hn
  intro hem T x y ht2 ht' hx hy hy' hh
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have tp : 0 < T := by linarith
  have hl : 2*C+2 ≤ log n := hlog
  have lp : 0<log n := by linarith
  have dp : 0 ≤ y-x := sub_nonneg.mpr hy
  let L := ((n:ℝ)^2)^τ
  let m := ∑ z ∈ nontrivialZerosUpTo L,(zeroMultiplicity z:ℝ)*((n:ℝ)^2)^(z.re-1)
  have low : (log n)^(a+1)*m ≤ 1 := by
    have he : log n ≤ log ((n:ℝ)^2) := by rw [Real.log_pow]; norm_num; linarith
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lp.le he (a+1))
      (by unfold m; positivity : 0 ≤ m)).trans hmass
  have up : (log n)^(a+1) * (C*((n:ℝ)^2/T)*(log n)^2) ≤ C*(y-x) := by
    apply (le_of_mul_le_mul_left _ tp)
    rw [pow_succ]
    rw [pow_add] at hh
    have he : T*((log n)^a*log n*(C*((n:ℝ)^2/T)*(log n)^2)) =
        C*((n:ℝ)^2*((log n)^a*(log n)^3)) := by field_simp
    rw [he,mul_left_comm T C]
    exact mul_le_mul_of_nonneg_left hh hC.le
  have eq : packet n τ T x y-((y-x:ℝ):ℂ) =
      (zeroPath n T y-zeroPath n T x-((y-x:ℝ):ℂ))-(zeroPath n L y-zeroPath n L x) := by
    dsimp only [packet,L]
    ring
  rw [eq]
  have htall := (norm_sub_le ..).trans (add_le_add (H n hn hem T x y ht2 ht' hx hy hy')
    (low_increment np hx hy L))
  apply le_of_mul_le_mul_left _ lp
  rw [←mul_assoc,←pow_succ']
  apply (mul_le_mul_of_nonneg_left htall (pow_nonneg lp.le (a+1))).trans
  change _ * (_ + (y-x)*m) ≤ _
  linarith only [up,mul_le_mul_of_nonneg_right low dp,
    mul_le_mul_of_nonneg_right (show C+1 ≤ log n by linarith) dp]

#print axioms forced_band

end LocalLegendre.Spectral
