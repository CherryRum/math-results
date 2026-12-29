import Conjectures.Goldbach.LocalLegendreSpectralWeyl

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

private theorem exponential_bound (S : Finset ℂ) {N D a u b r : ℝ}
    (hn : 1<N) (hd : 0<D) (ha : 0≤a) (hu : 0<u) (hb : 0≤b)
    (strip : ∀ z ∈ S, z.re ≤ 1)
    (gap : ∀ z ∈ S, r ≤ (u*log N)*(1-z.re))
    (cnt : ∀ d : ℝ, 0≤d → census S d ≤ D*N^(a*d)) :
    (∑ z ∈ S, (zeroMultiplicity z:ℝ) * N^((a+u*(1+b))*(z.re-1))) ≤
       (D*exp (a/u)/(1-exp (-1)))*exp (-b*r) := by
  let x (z : ℂ) := (u*log N)*(1-z.re)
  let w (z : ℂ) := (zeroMultiplicity z:ℝ)
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  have xp (z : ℂ) (hz : z ∈ S) : 0 ≤ x z :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (strip z hz))
  have ch (t : ℝ) (h : 0 ≤ t) :
      (∑ z ∈ S with x z ≤ t,w z) ≤ D*exp ((a/u)*t) := by
    let d := t/(u*log N)
    have hh : (∑ z ∈ S with x z ≤ t,w z) ≤ census S d := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.cast_nonneg _)
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,(le_div_iff₀' (by positivity : 0<u*log N)).mpr hz'⟩
    apply (hh.trans (cnt d (by unfold d; positivity))).trans_eq
    rw [Real.rpow_def_of_pos np]
    unfold d
    congr 2
    field_simp
  apply le_trans _ (finite_density_exponential_moment S w x (div_nonneg ha hu.le) hd.le hb
    (fun z _ => Nat.cast_nonneg _) xp gap ch)
  apply le_of_eq
  apply sum_congr rfl
  intro z _
  rw [Real.rpow_def_of_pos np]
  unfold x w
  congr 2
  field_simp
  ring

theorem bulk_mass {e : ℝ} (he : 0<e) (he' : e ≤ 1/100) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℝ in atTop,
      (∑ z ∈ bulkZeros N e,(zeroMultiplicity z:ℝ)*((N^2)^2)^(z.re-1)) ≤
        C*(log N)^23*N^(-gain e) := by
  obtain ⟨C,hC,H⟩ := profiles he he'
  have hp : 0 < 1-exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨C*exp ((4-e)/e)/(1-exp (-1)),by positivity,?_⟩
  filter_upwards [H,eventually_gt_atTop (1:ℝ)] with N c hn
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  let D := C*(log N)^23*N^(-gain e)
  have strip (z : ℂ) (hz : z ∈ bulkZeros N e) : z.re ≤ 1 :=
    (mem_nontrivialZerosUpTo.mp (mem_filter.mp hz).1).2.2.1.le
  have gap (z : ℂ) (hz : z ∈ bulkZeros N e) : 0 ≤ e*log N*(1-z.re) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (strip z hz))
  have cnt (d : ℝ) (hd : 0≤d) : census (bulkZeros N e) d ≤ D*N^((4-e)*d) := by
    apply (c d hd).2.trans_eq
    unfold D
    rw [mul_assoc (C*_ : ℝ),←Real.rpow_add np,sub_eq_neg_add]
  have h := exponential_bound _ hn (by unfold D; positivity : 0<D)
    (by linarith : 0≤4-e) he (le_refl (0:ℝ)) strip gap cnt
  apply le_trans _ (h.trans_eq ?_)
  · apply le_of_eq
    apply sum_congr rfl
    intro z _
    rw [←Real.rpow_natCast_mul (sq_nonneg N),←Real.rpow_natCast_mul np.le]
    congr 2
    norm_num
    ring
  · unfold D
    rw [neg_zero,zero_mul,Real.exp_zero]
    ring


theorem growing_gap {e : ℝ} (he : 0<e) (he' : e ≤ 1/100) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ z ∈ box N e,
      (k:ℝ)*log (log N) ≤ (e/2*log N)*(1-z.re) := by
  obtain ⟨d,hd,H⟩ := vinogradovKorobov_box_gap vinogradovKorobov_zero_gap
  have grow := tendsto_pow_atTop (by decide : 2≠(0:ℕ)) (α:=ℝ)
  filter_upwards [grow.eventually H,grow.eventually
    (huxley_interval_parameters (a:=2) (by norm_num) (c:=1) (by norm_num)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (2*k/(e*d)),eventually_gt_atTop (1:ℝ)] with N gap hp hl hn
  intro z hz
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  have ht : N^(1+e) ≤ N^2 := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
  obtain ⟨h0,h1,h2,h3⟩ := mem_nontrivialZerosUpTo.mp hz
  have g := gap z (mem_nontrivialZerosUpTo.mpr ⟨h0,h1,h2,h3.trans ht⟩)
  let l := log (log (N^2))
  let V := vinogradovKorobovDenom (N^2)
  obtain ⟨_,hl1,hV,hF,hsmall,_⟩ := hp
  rw [hF,Real.rpow_two] at hsmall
  change V*l^2 ≤ log (N^2)/2 at hsmall
  rw [Real.log_pow] at hsmall
  norm_num at hsmall
  change d ≤ (1-z.re)*V at g
  have hg : d*l^2 ≤ log N*(1-z.re) := by
    linarith only [mul_le_mul_of_nonneg_right g (sq_nonneg l),
      mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr h2.le)]
  have hh : log (log N) ≤ l := Real.log_le_log lp
    (Real.log_le_log np (by nlinarith : N ≤ N^2))
  change 2*k/(e*d) ≤ log (log N) at hl
  have hprod := (div_le_iff₀ (by positivity : 0<e*d)).mp (hl.trans hh)
  change 1 ≤ l at hl1
  linarith only [mul_le_mul_of_nonneg_right hprod (show 0≤l by linarith),
    mul_le_mul_of_nonneg_left hg he.le, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k)]

theorem right_mass {e : ℝ} (he : 0<e) (he' : e ≤ 1/100) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, (log N)^k *
      (∑ z ∈ rightZeros N e,(zeroMultiplicity z:ℝ)*(N^2)^(z.re-1)) ≤ 1 := by
  obtain ⟨C,hC,H⟩ := profiles he he'
  let A := (2-e)/(e/2)
  let K := C*exp A/(1-exp (-1))
  have hp : 0 < 1-exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  filter_upwards [H,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop K,
    growing_gap he he' (k+24)] with N c hn hL gap
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  have strip (z : ℂ) (hz : z ∈ rightZeros N e) : z.re ≤ 1 :=
    (mem_nontrivialZerosUpTo.mp (mem_filter.mp hz).1).2.2.1.le
  have h := exponential_bound (rightZeros N e) hn
    (by positivity : 0<C*(log N)^23) (by linarith : 0≤2-e) (by positivity : 0<e/2)
    zero_le_one strip (fun z hz => gap z (mem_filter.mp hz).1) (fun d hd => (c d hd).1)
  have eq : (∑ z ∈ rightZeros N e,(zeroMultiplicity z:ℝ)*(N^2)^(z.re-1)) =
      ∑ z ∈ rightZeros N e,(zeroMultiplicity z:ℝ)*N^((2-e+e/2*(1+1))*(z.re-1)) := by
    apply sum_congr rfl
    intro z _
    rw [←Real.rpow_natCast_mul np.le]
    congr 2
    norm_num
  rw [eq]
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg lp.le k)).trans
  have heq : exp (-1 * (↑(k+24:ℕ)*log (log N))) = ((log N)^(k+24))⁻¹ := by
    rw [neg_one_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log lp]
  rw [heq]
  change (log N)^k*(C*(log N)^23*exp A/(1-exp (-1))*_) ≤ _
  calc
    _ = K/log N := by unfold K; rw [pow_add]; field_simp
    _ ≤ 1 := (div_le_one lp).mpr hL

#print axioms bulk_mass
#print axioms right_mass

end LocalLegendre.Spectral
