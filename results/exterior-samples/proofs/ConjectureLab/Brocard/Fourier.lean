module

public import ConjectureLab.Brocard.Statement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Short-interval consequences of a Fourier test. The analytic lower bound
for a specified weighted prime sum is a hypothesis. -/

@[expose] public section
namespace ConjectureLab.Brocard.Fourier
open Real Finset
open scoped Classical

noncomputable section

def width (L : ℝ) : ℝ := 0.8511 * (L - log L - 1.3)

def band (p : ℕ) : Finset ℕ :=
  (Ioo (p^2) ((2*p)^2)).filter fun n =>
    n.Prime ∧ (n:ℝ) < ((p:ℝ)+width (log p))^2

def value (W : ℝ → ℝ) (p n : ℕ) : ℝ :=
  let d := width (log p)
  log n / √(n:ℝ) * W (log ((n:ℝ) / (p*(p+d))) / log ((p+d)/p))

/-- An explicit hypothesis on the Fourier window restricted to the primes
in its central interval. See Fourier.md for the paper derivation. -/
def Input (W : ℝ → ℝ) : Prop :=
  (∀ u, W u ≤ 0.7) ∧
  ∀ p : ℕ, 70500000000000 ≤ p →
    let L := log (p:ℝ)
    let d := width L
    d - 0.78128 * (L - log d) - 0.08202 * d + 1.294 ≤
      ∑ n ∈ band p, value W p n

theorem logs {p : ℕ} (hp : 70500000000000 ≤ p) : 31 ≤ log (p:ℝ) := by
  have h : (70500000000000:ℝ) ≤ p := by exact_mod_cast hp
  apply (le_log_iff_exp_le (by linarith : 0 < (p:ℝ))).mpr
  have hx := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 31
  rw [← exp_nat_mul] at hx
  norm_num at hx
  linarith

private theorem width_lower {L : ℝ} (hl : 31 ≤ L) : 0.72*L ≤ width L := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < L/(2^5))
  rw [log_div (by linarith) (by norm_num),log_pow] at h
  norm_num at h
  unfold width
  linarith [log_two_lt_d9]

theorem lower {L : ℝ} (hl : 31 ≤ L) :
    0.00001 * L <
      width L - 0.78128 * (L - log (width L)) - 0.08202 * width L + 1.294 := by
  have hw := width_lower hl
  have hd : 0 < width L := by linarith
  have hq : L / width L ≤ 25/18 := (div_le_iff₀ hd).mpr (by linarith)
  have h : log (L / width L) ≤ 0.35 :=
    (log_le_iff_le_exp (by positivity)).mpr
      (hq.trans (by linarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.35)]))
  rw [log_div (by linarith) hd.ne'] at h
  have hdlog : log L ≤ L/6 := by unfold width at hw; linarith
  unfold width at *
  linarith

private theorem cap {p n : ℕ} (hp : 70500000000000 ≤ p) (hn : p^2 < n)
    {W : ℝ → ℝ} (hw : ∀ u, W u ≤ 0.7) :
    value W p n ≤ 1.4 * log p / p := by
  have hx : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h : (p:ℝ)^2 < n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := (sq_nonneg _).trans_lt h
  have hs := sqrt_pos_of_pos hn'
  have hr : (p:ℝ) ≤ √(n:ℝ) := by
    simpa only [sqrt_sq hx.le] using sqrt_le_sqrt h.le
  have hl := logs hp
  have ht := log_le_sub_one_of_pos (div_pos hs hx)
  rw [log_div hs.ne' hx.ne'] at ht
  have hq : 1 ≤ √(n:ℝ) / p := (one_le_div hx).mpr hr
  have he : log (√(n:ℝ)) ≤ log p * (√(n:ℝ) / p) := by
    nlinarith [mul_nonneg (show 0 ≤ log (p:ℝ)-1 by linarith) (sub_nonneg.mpr hq)]
  have hlog : log (n:ℝ) = 2 * log (√(n:ℝ)) := by
    simpa only [sq_sqrt hn'.le,Nat.cast_ofNat] using log_pow (√(n:ℝ)) 2
  have hl' : 0 ≤ log (n:ℝ) := log_nonneg (by
    have hh : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    nlinarith)
  unfold value
  dsimp only
  refine le_trans (mul_le_mul_of_nonneg_left (hw _) (div_nonneg hl' hs.le)) ?_
  rw [hlog]
  field_simp
  field_simp at he
  linarith

theorem many {W : ℝ → ℝ} (H : Input W) {p q : ℕ} (hp : 70500000000000 ≤ p)
    (hg : (p:ℝ) + width (log p) ≤ q) :
    p < 150000 * primeCount (p^2) (q^2) := by
  have hl := logs hp
  have hx : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hw := width_lower hl
  have hb : band p ⊆ (Ioo (p^2) (q^2)).filter Nat.Prime := by
    intro n hn
    obtain ⟨hi,hpr,hv⟩ := mem_filter.mp hn
    have hlt := hv.trans_le (pow_le_pow_left₀ (by linarith) hg 2)
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨(mem_Ioo.mp hi).1,by exact_mod_cast hlt⟩,hpr⟩
  have hc : #(band p) ≤ primeCount (p^2) (q^2) := card_le_card hb
  have hs := sum_le_sum (s := band p) (fun n hn =>
    cap hp (mem_Ioo.mp (mem_filter.mp hn).1).1 H.1)
  rw [sum_const,nsmul_eq_mul] at hs
  have h := (lower hl).trans_le ((H.2 p hp).trans hs)
  have hpos : 0 < log (p:ℝ) := by linarith
  field_simp at h
  have h' : (p:ℝ) < 150000 * #(band p) := by linarith [Nat.cast_nonneg (α:=ℝ) #(band p)]
  exact lt_of_lt_of_le (by exact_mod_cast h' : p < 150000 * #(band p)) (Nat.mul_le_mul_left _ hc)

theorem four {W : ℝ → ℝ} (H : Input W) {p q : ℕ} (hp : 70500000000000 ≤ p)
    (hg : (p:ℝ) + width (log p) ≤ q) : 4 ≤ primeCount (p^2) (q^2) := by
  have := many H hp hg
  omega

theorem width_84 {p : ℕ} (hp : 70500000000000 ≤ p) (hu : p ≤ 10^45) :
    width (log p) ≤ 84 := by
  have hl := logs hp
  have hpos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlog : log (p:ℝ) ≤ 104 := by
    apply (log_le_iff_le_exp hpos).mpr
    refine le_trans (by exact_mod_cast hu : (p:ℝ) ≤ 10^45) ?_
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith [exp_one_gt_d9] : 2.718 ≤ exp 1) 104
    rw [← exp_nat_mul] at he
    norm_num at he ⊢
    linarith
  unfold width
  by_cases h : log (p:ℝ) ≤ 98
  · linarith [log_nonneg (by linarith : 1 ≤ log (p:ℝ))]
  · have hs := log_le_log (by norm_num : (0:ℝ) < 2^6)
      (by linarith : (2:ℝ)^6 ≤ log p)
    rw [log_pow] at hs
    norm_num at hs
    linarith [log_two_gt_d9]

theorem gap_84 {W : ℝ → ℝ} (H : Input W) {p q : ℕ} (hp : 70500000000000 ≤ p)
    (hu : p ≤ 10^45) (hg : p+84 ≤ q) :
    p < 150000 * primeCount (p^2) (q^2) := by
  apply many H hp
  exact (add_le_add_right (width_84 hp hu) (p:ℝ)).trans (by exact_mod_cast hg)


private theorem width_le {L : ℝ} (hl : 31 ≤ L) :
    width L ≤ 0.8511 * (L - 3.4 - 1.3) := by
  have h0 := one_sub_inv_le_log_of_pos (show (0:ℝ) < 31/(2^5) by norm_num)
  rw [log_div (by norm_num) (by norm_num),log_pow] at h0
  norm_num at h0
  unfold width
  linarith [log_two_gt_d9,log_le_log (by norm_num : (0:ℝ)<31) hl]

theorem gap_24 {W : ℝ → ℝ} (H : Input W) {p q : ℕ} (hp : 70500000000000 ≤ p)
    (hu : p ≤ 10^14) (hg : p+24 ≤ q) :
    p < 150000 * primeCount (p^2) (q^2) := by
  have hpos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlog : log ((p:ℝ)^2) ≤ 65 := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith [exp_one_gt_d9] : 2.718 ≤ exp 1) 65
    rw [← exp_nat_mul] at he
    refine (pow_le_pow_left₀ hpos.le (by exact_mod_cast hu : (p:ℝ) ≤ 10^14) 2).trans ?_
    norm_num at he ⊢
    linarith
  rw [log_pow] at hlog
  norm_num at hlog
  apply many H hp
  linarith [width_le (logs hp),show (p:ℝ)+24 ≤ q by exact_mod_cast hg]

theorem gap_28 {W : ℝ → ℝ} (H : Input W) {p q : ℕ} (hp : 70500000000000 ≤ p)
    (hu : p ≤ 10^16) (hg : p+28 ≤ q) :
    p < 150000 * primeCount (p^2) (q^2) := by
  have hpos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlog : log (p:ℝ) ≤ 37 := by
    apply (log_le_iff_le_exp hpos).mpr
    refine le_trans (by exact_mod_cast hu : (p:ℝ) ≤ 10^16) ?_
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith [exp_one_gt_d9] : 2.718 ≤ exp 1) 37
    rw [← exp_nat_mul] at he
    norm_num at he ⊢
    linarith
  apply many H hp
  linarith [width_le (logs hp),show (p:ℝ)+28 ≤ q by exact_mod_cast hg]

theorem through_45 {W : ℝ → ℝ} (H : Input W)
    (hfinite : ∀ n : ℕ, 2 ≤ n → n ≤ 70500000000000 → BothHalves n)
    {i : ℕ} (hi : 1 ≤ i) (hu : primeAt i ≤ 10^45)
    (hg : primeAt i + 84 ≤ primeAt (i+1)) :
    4 ≤ primeCount (primeAt i ^ 2) (primeAt (i+1) ^ 2) := by
  by_cases h : primeAt i + 1 ≤ 70500000000000
  · exact of_bothHalves_up_to hfinite hi h
  have hm := gap_84 H (by omega) hu hg
  omega

open Filter

/-- Eventual short-interval estimate supplied by Theorem 3 of
Carneiro–Milinovich–Soundararajan and a bound d on the reciprocal extremum. -/
def AsymptoticInput (d : ℝ) : Prop :=
  ∀ c α : ℝ, 0 < c → 0 ≤ α → (1 + 2*α)*d < c →
    ∀ᶠ x : ℝ in atTop, ∃ s : Finset ℕ,
      (∀ r ∈ s, Nat.Prime r ∧ x < (r:ℝ) ∧ (r:ℝ) ≤ x+c*√x*log x) ∧ α*√x < #s

def EventuallyMany (c : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, (p:ℝ) + c*log p ≤ q →
    p < 1000000 * primeCount (p^2) (q^2)

theorem eventually_gap {d c : ℝ} (H : AsymptoticInput d) (hc : 0 < c)
    (h : (1 + 2*0.000001)*d < c) : EventuallyMany c := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (H c 0.000001 hc (by norm_num) h)
  unfold EventuallyMany
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N),
    eventually_ge_atTop 2] with p hp hp2
  intro q hg
  have hpos : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hsq : N ≤ (p:ℝ)^2 := hp.trans (by nlinarith)
  obtain ⟨s,hs,hm⟩ := hN _ hsq
  rw [sqrt_sq (Nat.cast_nonneg _)] at hm
  have hsub : s ⊆ (Ioo (p^2) (q^2)).filter Nat.Prime := by
    intro n hn
    obtain ⟨hpr,hl,hu⟩ := hs n hn
    rw [sqrt_sq (Nat.cast_nonneg _), log_pow, Nat.cast_ofNat] at hu
    have hcl := mul_pos hc (log_pos hpos)
    have hq := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ p + c*log p) hg 2
    have ht : (n:ℝ) < (q:ℝ)^2 := by nlinarith only [hu,hq,sq_pos_of_pos hcl]
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by exact_mod_cast hl,by exact_mod_cast ht⟩,hpr⟩
  have hk : #s ≤ primeCount (p^2) (q^2) := card_le_card hsub
  have hh : (p:ℝ) < 1000000 * (#s:ℝ) := by linarith
  exact (show p < 1000000 * #s by exact_mod_cast hh).trans_le (Nat.mul_le_mul_left _ hk)

theorem classical_bound (H : AsymptoticInput 0.83395124) :
    EventuallyMany 0.833953 := eventually_gap H (by norm_num) (by norm_num)

theorem three_bound (H : AsymptoticInput 0.8252274) :
    EventuallyMany 0.82523 := eventually_gap H (by norm_num) (by norm_num)

end
end ConjectureLab.Brocard.Fourier
