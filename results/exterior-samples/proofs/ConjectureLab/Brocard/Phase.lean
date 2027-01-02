module

public import ConjectureLab.Brocard.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite signed zero sums forced by a deficient square interval.
The explicit formula estimate for these sums is a hypothesis. -/

@[expose] public section
namespace ConjectureLab.Brocard.Phase
open Real
noncomputable section

def step (p : ℕ) : ℝ := log (((p:ℝ)+2)/p)
def height (p : ℕ) (r : ℝ) : ℝ := π / (r * step p)
def mass (r : ℝ) : ℝ := π^2*r*(1-r^2)/2

/-- Angular Fourier transform at nonnegative frequency s. -/
def kernel (r s : ℝ) : ℝ :=
  let t := r*s
  π*r/4 * ((1+r^2)*sin t + (1-r^2)*(π-t)*cos t)

/-- The list records positive ordinates, with multiplicity. Only entries
at or below the specified height contribute. -/
def score (γ : List ℝ) (p : ℕ) (r : ℝ) : ℝ :=
  let a := (p:ℝ)*((p:ℝ)+2)
  2*step p * (((γ.filter (fun t => decide (t ≤ height p r))).map
    (fun t => cos (t*log a) * kernel r (step p*t))).sum)

def Input (Γ : ℕ → List ℝ) : Prop :=
  ∀ p : ℕ, 70500000000000 ≤ p → ∀ r : ℝ, 1/2 ≤ r → r < 1 →
    mass r - 360*(log p)^2/p ≤
      score (Γ p) p r + 2*log p / p * primeCount (p^2) ((p+2)^2)

theorem size {p : ℕ} (hp : 70500000000000 ≤ p) :
    (log (p:ℝ))^2 / p ≤ 0.000000000034 := by
  have hl := Fourier.logs hp
  have he : (29000000000000:ℝ) ≤ exp 31 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71828)
      (by linarith [exp_one_gt_d9] : 2.71828 ≤ exp 1) 31
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  have hx : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have he' := mul_le_mul_of_nonneg_right he (exp_pos (log p - 31)).le
  rw [← exp_add, add_sub_cancel, exp_log hx] at he'
  apply (div_le_iff₀ hx).mpr
  have h := quadratic_le_exp_of_nonneg (sub_nonneg.mpr hl)
  nlinarith only [h,he',hl,hx,sq_nonneg (log (p:ℝ)-31)]

theorem necessary {Γ : ℕ → List ℝ} (H : Input Γ) {p q : ℕ}
    (hp : 70500000000000 ≤ p) (hg : p+2 ≤ q)
    (hc : primeCount (p^2) (q^2) < 4) {r : ℝ} (hr : 1/2 ≤ r) (hu : r < 1) :
    mass r - 361*((log p)^2 / p) ≤ score (Γ p) p r := by
  have h := H p hp r hr hu
  have hh := primeCount_mono (a := p^2) le_rfl (Nat.pow_le_pow_left hg 2)
  have hn : (primeCount (p^2) ((p+2)^2):ℝ) ≤ 3 :=
    by exact_mod_cast (show primeCount (p^2) ((p+2)^2) ≤ 3 by omega)
  have hl := Fourier.logs hp
  have hx : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hb : 2*log p / p * primeCount (p^2) ((p+2)^2) ≤ (log p)^2 / p := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ log (p:ℝ) by linarith) (sub_nonneg.mpr hn)]
  rw [mul_div_assoc] at h
  linarith

theorem height_bound {p : ℕ} (hp : 70500000000000 ≤ p) {r : ℝ} (hr : 1/2 ≤ r) :
    height p r ≤ π * (p+2) / (2*r) := by
  have hx : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hr' : 0 < r := by linarith
  have hs : 2 / ((p:ℝ)+2) ≤ step p := by
    unfold step
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div]
    field_simp
    linarith
  have hstep : 0 < step p := lt_of_lt_of_le (by positivity) hs
  unfold height
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hb := (div_le_iff₀ (by positivity : (0:ℝ) < p+2)).mp hs
  nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ π*r by positivity)]

theorem low_height {p : ℕ} (hp : 70500000000000 ≤ p) :
    height p 0.999999 < 1.5708*p := by
  refine (height_bound hp (by norm_num : (1:ℝ)/2 ≤ 0.999999)).trans_lt ?_
  have h : (70500000000000:ℝ) ≤ p := by exact_mod_cast hp
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2*0.999999)]
  nlinarith [pi_lt_d6]

theorem simultaneous {Γ : ℕ → List ℝ} (H : Input Γ) {p q : ℕ}
    (hp : 70500000000000 ≤ p) (hg : p+2 ≤ q)
    (hc : primeCount (p^2) (q^2) < 4) :
    0.00000984 < score (Γ p) p 0.999999 ∧
    0.84385 < score (Γ p) p 0.9 ∧ 1.8994 < score (Γ p) p 0.57735 := by
  have hπ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.141592) pi_gt_d6.le 2
  have aux (r : ℝ) (hr : 1/2 ≤ r) (hu : r < 1) := necessary H hp hg hc hr hu
  refine ⟨lt_of_lt_of_le ?_ (aux 0.999999 (by norm_num) (by norm_num)),
    lt_of_lt_of_le ?_ (aux 0.9 (by norm_num) (by norm_num)),
    lt_of_lt_of_le ?_ (aux 0.57735 (by norm_num) (by norm_num))⟩
  all_goals unfold mass; linarith [size hp]

theorem adaptive {Γ : ℕ → List ℝ} (H : Input Γ) {p q : ℕ}
    (hp : 70500000000000 ≤ p) (hg : p+2 ≤ q)
    (hc : primeCount (p^2) (q^2) < 4) :
    let e := (log (p:ℝ))^2 / p
    let r := 1-64*e
    height p r ≤ π*p/2 + 105*(log p)^2 ∧ 260*e < score (Γ p) p r := by
  let e := (log (p:ℝ))^2 / p
  let r := 1-64*e
  change height p r ≤ π*p/2 + 105*(log p)^2 ∧ 260*e < score (Γ p) p r
  have hx : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hl := Fourier.logs hp
  have he : 0 < e := div_pos (sq_pos_of_pos (by linarith)) hx
  have hsmall : e ≤ 0.000000000034 := size hp
  have hr : 0.999 ≤ r := by unfold r; linarith
  have hr' : 1/2 ≤ r := by linarith
  have hu : r < 1 := by unfold r; linarith
  constructor
  · refine (height_bound hp hr').trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 2*r)]
    have hsq : 961 ≤ (log (p:ℝ))^2 := by nlinarith
    have hid : (p:ℝ)*r = p - 64*(log p)^2 := by
      unfold r e
      field_simp
    have h1 := mul_le_mul_of_nonneg_right pi_lt_d2.le (sq_nonneg (log (p:ℝ)))
    have h2 := mul_le_mul_of_nonneg_right hr (sq_nonneg (log (p:ℝ)))
    linarith only [congrArg (fun t : ℝ => π*t) hid,h1,h2,hsq,pi_lt_d2]
  · refine lt_of_lt_of_le ?_ (necessary H hp hg hc hr' hu)
    have hπ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) pi_gt_d2.le 2
    have h1 := mul_le_mul hπ hr (by norm_num) (sq_nonneg _)
    have h2 := mul_le_mul h1 (show 1.999 ≤ 1+r by linarith) (by norm_num) (by positivity)
    have hh := mul_le_mul_of_nonneg_right h2 he.le
    change 260*e < mass r - 361*e
    unfold mass
    have hid : 1-r = 64*e := by unfold r; ring
    rw [show 1-r^2 = (1+r)*(64*e) by rw [← hid]; ring]
    linarith

end
end ConjectureLab.Brocard.Phase
