import Conjectures.Goldbach.LocalLegendreZeroDensity
import Conjectures.Goldbach.LocalSquareRichIntervals

/-! The zero estimates and the smoothed explicit formula come from
DyadicCellShortPrimeFloor. Here the smoothing width is free and the
two width-dependent upper bounds are balanced at the chosen splitting height. -/
namespace LocalLegendre.SmoothedWindow
open Finset Filter GoldbachOC103 Vx V7e V86 V1e V6i
noncomputable section

def width (v x : ℝ) := x^(1-v) * (Real.log x)^6 * Real.sqrt (Real.log x)
def scale (v x : ℝ) := width v x * Real.log x

private theorem balance {v x : ℝ} (hx : 0 < x) (hl : 0 ≤ Real.log x) :
    (width v x)^2 * Real.log x * (x^v)^2 = x^2*(Real.log x)^14 := by
  have he : (x^(1-v))^2*(x^v)^2=x^2 := by
    rw [← mul_pow, ← Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
  have hs := Real.sq_sqrt hl
  unfold width
  linear_combination (norm := ring_nf)
    (Real.log x)^13 * (x^(1-v))^2 * (x^v)^2 * hs + (Real.log x)^14 * he

/-- For the finite packet estimates at this splitting height,
one of the two normalized error majorants is at least this scale. -/
theorem smoothing_budget_floor {v x d : ℝ} (hx : 1 < x) (hd : 0 < d) :
    scale v x ≤ max (d*Real.log x) (x^2*(Real.log x)^14/(d*(x^v)^2)) := by
  have hl := Real.log_pos hx
  have hpos : 0 < x := by linarith
  have hw : 0 < width v x := by unfold width; positivity
  by_cases h : width v x ≤ d
  · exact (mul_le_mul_of_nonneg_right h hl.le).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← balance (v:=v) hpos hl.le]
    unfold scale
    have hh := mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ width v x*Real.log x*(x^v)^2 by positivity)
    nlinarith only [hh]

private theorem residual {x d : ℝ} (hx : 1 ≤ x) (hl : 0 ≤ Real.log x)
    (hd : Real.sqrt x ≤ d) : d*Real.log x+Real.sqrt x*Real.log x/d+
      x^2*Real.log x/(d*x) ≤ 3*d*Real.log x := by
  have hxp : 0 < x := by linarith
  have hroot := Real.sq_sqrt hxp.le
  have h1 : 1 ≤ Real.sqrt x := (Real.one_le_sqrt).mpr hx
  have hdp : 0 < d := by linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
  have ha : Real.sqrt x * Real.log x / d ≤ d*Real.log x := by
    apply (div_le_iff₀ hdp).mpr
    nlinarith [mul_le_mul_of_nonneg_right hd hl, mul_le_mul_of_nonneg_left (h1.trans hd) (show 0 ≤ d*Real.log x by positivity)]
  have hb : x^2*Real.log x/(d*x) ≤ d*Real.log x := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (show x ≤ d^2 by linarith) (show 0 ≤ x*Real.log x by positivity)]
  linarith

private theorem wide_enough (v : ℝ) (hv₀ : 0 < v) (hv : v < 1/3) : ∀ᶠ x : ℝ in atTop, 4 ≤ x ∧ 1 ≤ Real.log x ∧
    Real.sqrt x ≤ width v x ∧ width v x ≤ x/2 ∧ 2 ≤ x^v := by
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_power_log_bound (1-v) 1 2 1 7 (by linarith) (by norm_num),
    (tendsto_rpow_atTop hv₀).eventually_ge_atTop 2] with x hx hl hb hv
  have hx1 : 1 ≤ x := by linarith
  have hp : 0 < x := by linarith
  have hs : 1 ≤ Real.sqrt (Real.log x) := Real.one_le_sqrt.mpr hl
  have hu : Real.sqrt (Real.log x) ≤ Real.log x := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Real.log x),sq_nonneg (Real.sqrt (Real.log x)-1)]
  have ha : Real.sqrt x ≤ x^(1-v) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hb' := hb.2
  rw [Real.rpow_one,one_mul] at hb'
  refine ⟨hx,hl,?_,?_,hv⟩
  · unfold width
    apply ha.trans
    calc _ ≤ x^(1-v)*(Real.log x)^6 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
         _ ≤ _ := le_mul_of_one_le_right (by positivity) hs
  · unfold width
    have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ x^(1-v)*(Real.log x)^6 by positivity)
    nlinarith only [hh,hb']

theorem prime_window (v : ℝ) (hv₀ : 0 < v) (hv₁ : v < 1/3) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ h : ℕ,
    K*scale v x ≤ h → h ≤ x → (h:ℝ)/2 ≤ Chebyshev.theta ((x:ℝ)+h)-Chebyshev.theta x := by
  obtain ⟨C,hC,Xz,hz⟩ := LocalLegendre.ZeroDensity.height_bounds v hv₁
  obtain ⟨D,hD,hpoint⟩ := V10s
  obtain ⟨P,hP⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := 16*(576*C+3*D+2*|P|+1)
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  have hlim := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hlim.eventually (wide_enough v hv₀ hv₁),hlim.eventually_ge_atTop Xz,
    (Real.tendsto_log_atTop.comp hlim).eventually_ge_atTop (32*C)] with x hwide hxz hlowC
  intro h hscale hupper
  let X : ℝ := x
  obtain ⟨hX4,hL1,hw1,hw2,hV2⟩ := hwide
  change 4 ≤ X at hX4
  change 1 ≤ Real.log X at hL1
  change Real.sqrt X ≤ width v X at hw1
  change width v X ≤ X/2 at hw2
  change 2 ≤ X^v at hV2
  change 32*C ≤ Real.log X at hlowC
  change K*scale v X ≤ h at hscale
  have hXp : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hl : 0 < Real.log X := by linarith
  have hd1 : 1 ≤ width v X := (Real.one_le_sqrt.mpr hX1).trans hw1
  have hd : 0 < width v X := by linarith
  have hv : 0 < X^v := by positivity
  have hvle : X^v ≤ X := (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : v ≤ 1)).trans_eq (Real.rpow_one X)
  have hu : (h:ℝ) ≤ X := by dsimp [X]; exact_mod_cast hupper
  have hhn : 0 ≤ (h:ℝ) := by positivity
  obtain ⟨hlo,hcount⟩ := hz X hxz hX4 hL1 hV2 hvle
  let S := V3b X
  let V := X^v
  let k := C*(Real.log X)^14/(V*Real.sqrt V)
  have hk : 0 ≤ k := by dsimp [k,V]; positivity
  have hS : ∀ c ∈ S, |c.val.1.im| ≤ X := fun c hc => (V5l X c).mp hc
  have hpacket := smoothed_packet_of_weight_bounds S (fun c => c.val.1) X X h (width v X) V
    (C/(Real.log X)^4) k (by linarith) le_rfl (by linarith) hhn hu hd hw2 hv hk
    (fun c _ => c.property.1.1) (fun c _ => c.property.1.2.1.le)
    (hlo _ (fun c hc => (mem_filter.mp hc).2))
    (fun v hvv => weight_count_clamp _ X V k v hv hvle hk hvv
      (fun c hc => hS c (mem_filter.mp hc).1) hcount)
  have hlow : 2*(h:ℝ)*(C/(Real.log X)^4) ≤ h/16 := by
    have hh : 2*C/(Real.log X)^4 ≤ 1/16 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have h4 : Real.log X ≤ (Real.log X)^4 := by simpa using pow_le_pow_right₀ hL1 (by decide : 1 ≤ 4)
      linarith
    calc _ = (h:ℝ)*(2*C/(Real.log X)^4) := by ring
         _ ≤ (h:ℝ)*(1/16) := mul_le_mul_of_nonneg_left hh hhn
         _ = _ := by ring
  have hhigh : 576*X^2*k/(width v X*Real.sqrt V) = 576*C*scale v X := by
    dsimp only [k]
    rw [high_coefficient_normalization C X V (width v X) hv hd]
    apply (div_eq_iff (by positivity)).mpr
    have hh := balance (v:=v) hXp hl.le
    dsimp only [V,scale]
    linear_combination -(576*C)*hh
  have hres := hpoint X X (width v X) X h hX4 ⟨le_rfl,by linarith⟩ hu hd1 hw2 (by linarith)
  have hrem := mul_le_mul_of_nonneg_left (residual hX1 hl.le hw1) hD.le
  have hnorm := norm_sub_le (V42 h X + V3q (fun u => ∑ c ∈ S, Ve u (h:ℝ) c.val.1) (width v X) X)
    (V3q (fun u => ∑ c ∈ S, Ve u (h:ℝ) c.val.1) (width v X) X)
  rw [add_sub_cancel_right] at hnorm
  have herr : ‖V42 h X‖ ≤ (h:ℝ)/4 := by
    rw [hhigh] at hpacket
    rw [mul_assoc 3, ← scale] at hrem
    change 16*(576*C+3*D+2*|P|+1)*scale v X ≤ h at hscale
    have hs : 0 ≤ scale v X := mul_nonneg hd.le hl.le
    have hsum := hnorm.trans (add_le_add (hres.trans hrem) hpacket)
    nlinarith only [hsum,hscale,hlow,mul_nonneg (abs_nonneg P) hs,hs,hhn]
  rw [GoldbachR11WindowBridge.norm_actual_principal_window_eq_abs_psi x h] at herr
  have hroot : Real.sqrt (X+h) ≤ 2*Real.sqrt X := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ X+(h:ℝ)),Real.sq_sqrt hXp.le,Real.sqrt_nonneg (X+h),Real.sqrt_nonneg X,
      sq_nonneg (Real.sqrt (X+h)-2*Real.sqrt X)]
  have hs : Real.sqrt X ≤ scale v X := hw1.trans (le_mul_of_one_le_right hd.le hL1)
  have hpp := (hP (X+h)).trans ((mul_le_mul_of_nonneg_right (le_abs_self P) (Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hroot (abs_nonneg P)))
  have hb := mul_le_mul_of_nonneg_left hs (abs_nonneg P)
  have hθ := Chebyshev.theta_le_psi X
  have hps := (abs_le.mp herr).1
  change -((h:ℝ)/4) ≤ Chebyshev.psi (X+h)-Chebyshev.psi X-h at hps
  change (h:ℝ)/2 ≤ Chebyshev.theta (X+h)-Chebyshev.theta X
  change 16*(576*C+3*D+2*|P|+1)*scale v X ≤ h at hscale
  have hs₀ : 0 ≤ scale v X := hw1.trans' (Real.sqrt_nonneg X) |>.trans (le_mul_of_one_le_right hd.le hL1)
  nlinarith only [hpp,hb,hps,hθ,hscale,hhn,mul_nonneg hC.le hs₀,mul_nonneg hD.le hs₀,hs₀]

#print axioms prime_window
#print axioms smoothing_budget_floor
end
end LocalLegendre.SmoothedWindow
