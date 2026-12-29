import Conjectures.Goldbach.LocalLegendreTentFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Vary the width while keeping the left endpoint fixed. Differencing a positive
cosine weight in reciprocal width produces just the fundamental sine mode. -/
noncomputable section
open Real Finset
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation

def theta (r m : ℕ) : ℝ := 2*Real.pi*r/m
def mass (a m : ℕ) : ℝ :=
  ∑i∈range m, if (a+(i+1)).Prime then (1-cos (theta (i+1) m))/(i+1:ℕ) else 0
def sine (a m : ℕ) : ℝ :=
  ∑i∈range m, if (a+(i+1)).Prime then -sin (theta (i+1) m) else 0
def slope (m : ℕ) : ℝ := 2*Real.pi/((m:ℝ)*(m+1))

private theorem cos_remainder (x y : ℝ) (hy : y<x) :
    |cos x-cos y+(x-y)*sin x| ≤ (x-y)^2 := by
  obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope cos (fun t => -sin t) hy
    continuous_cos.continuousOn (fun t _ => hasDerivAt_cos t)
  have eqn := (eq_div_iff (sub_ne_zero.mpr hy.ne')).mp hd
  have lip := abs_sin_sub_sin_le x c
  rw [abs_of_nonneg (sub_nonneg.mpr hc.2.le)] at lip
  rw [show cos x-cos y+(x-y)*sin x=(x-y)*(sin x-sin c) by linarith only [eqn,show -sin c*(x-y)= -(x-y)*sin c by ring],
    abs_mul,abs_of_pos (sub_pos.mpr hy),pow_two]
  exact mul_le_mul_of_nonneg_left (lip.trans (by linarith only [hc.1])) (sub_nonneg.mpr hy.le)

private theorem term_error {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (fit : r ≤ m) :
    |(1-cos (theta r (m+1)))/(r:ℝ)-(1-cos (theta r m))/(r:ℝ)
      - slope m*(-sin (theta r m))| ≤ (2*Real.pi)^2/((m:ℝ)*(m+1)^2) := by
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have rp : 0<(r:ℝ) := by exact_mod_cast hr
  have sp : 0<slope m := by unfold slope; positivity
  have diff : theta r m-theta r (m+1)=slope m*r := by
    unfold theta slope; push_cast; field_simp; ring
  have lt : theta r (m+1)<theta r m := by linarith only [diff,mul_pos sp rp]
  have val := cos_remainder _ _ lt
  have ident : (1-cos (theta r (m+1)))/(r:ℝ)-(1-cos (theta r m))/(r:ℝ)
      - slope m*(-sin (theta r m)) =
      (cos (theta r m)-cos (theta r (m+1))+(theta r m-theta r (m+1))*sin (theta r m))/r := by
    rw [diff]; field_simp; ring
  rw [ident,abs_div,abs_of_pos rp]
  apply (div_le_div_of_nonneg_right val rp.le).trans
  rw [diff]
  have v := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr fit) (sq_nonneg (slope m))
  calc (slope m*r)^2/r = (slope m)^2*r := by field_simp
       _ ≤ (slope m)^2*m := v
       _ = _ := by unfold slope; field_simp

theorem step {m : ℕ} (hm : 0 < m) (a : ℕ) :
    |mass a (m+1)-mass a m-slope m*sine a m| ≤ (2*Real.pi)^2/((m:ℝ)+1)^2 := by
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have last : theta (m+1) (m+1)=2*Real.pi := by unfold theta; push_cast; field_simp
  simp only [mass,sine,sum_range_succ _ m,last,cos_two_pi,sub_self,zero_div,ite_self,add_zero,
    mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _i∈range m,(2*Real.pi)^2/((m:ℝ)*(m+1)^2) := ?_
       _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; field_simp
  apply sum_le_sum; intro i hi
  by_cases p : (a+(i+1)).Prime
  · simpa only [p,ite_true] using term_error hm (Nat.zero_lt_succ i) (Nat.succ_le_of_lt (mem_range.mp hi))
  · simp only [p,ite_false,mul_zero,sub_self,abs_zero]; positivity

def transform (a L H : ℕ) : ℝ := ∑ m ∈ Ico L H,slope m*sine a m

theorem telescope {L H : ℕ} (lp : 0 < L) (fit : L ≤ H) (a : ℕ) :
    |mass a H-mass a L-transform a L H| ≤ (2*Real.pi)^2*(1/(L:ℝ)-1/H) := by
  induction H,fit using Nat.le_induction with
  | base => simp [transform]
  | succ H fit ih =>
    have hp : 0<(H:ℝ) := by exact_mod_cast (show 0 < H by omega)
    have expand : transform a L (H+1)=transform a L H+slope H*sine a H :=
      sum_Ico_succ_top fit _
    rw [expand,show mass a (H+1)-mass a L-(transform a L H+slope H*sine a H)=
      (mass a H-mass a L-transform a L H)+(mass a (H+1)-mass a H-slope H*sine a H) by ring]
    apply (abs_add_le ..).trans
    apply (add_le_add ih (step (by omega : 0 < H) a)).trans
    push_cast
    have comp : 1/((H:ℝ)+1)^2 ≤ 1/H-1/(H+1) := by
      field_simp; nlinarith
    linarith only [mul_le_mul_of_nonneg_left comp (sq_nonneg (2*Real.pi)),
      show (2*Real.pi)^2/((H:ℝ)+1)^2=(2*Real.pi)^2*(1/((H:ℝ)+1)^2) by ring]

theorem weighted_cap (g : ℕ → ℝ) {L H : ℕ} {c : ℝ} (lp : 0 < L) (fit : L ≤ H) (cp : 0≤c)
    (cap : ∀ m ∈ Ico L H,g m ≤ c*m) :
    (∑m ∈ Ico L H,slope m*g m) ≤ 2*Real.pi*c*(log H-log L) := by
  induction H,fit using Nat.le_induction with
  | base => simp
  | succ H fit ih =>
    have hp : 0<(H:ℝ) := by exact_mod_cast (show 0 < H by omega)
    have ih' := ih (fun m hm => cap m (mem_Ico.mpr ⟨(mem_Ico.mp hm).1,(mem_Ico.mp hm).2.trans (Nat.lt_succ_self _)⟩))
    have atH := cap H (mem_Ico.mpr ⟨fit,Nat.lt_succ_self _⟩)
    have hg := one_sub_inv_le_log_of_pos (div_pos (show 0<(H:ℝ)+1 by positivity) hp)
    rw [log_div (by positivity) hp.ne'] at hg
    have algebra : 1-(((H:ℝ)+1)/H)⁻¹=1/(H+1) := by field_simp; ring
    rw [algebra] at hg
    have v := mul_le_mul_of_nonneg_left atH (show 0 ≤ slope H by unfold slope; positivity)
    have rhs : slope H*(c*H)=2*Real.pi*c*(1/(H+1)) := by unfold slope; field_simp
    rw [rhs] at v
    have expand : (∑m ∈ Ico L (H+1),slope m*g m)=(∑m ∈ Ico L H,slope m*g m)+slope H*g H := sum_Ico_succ_top fit _
    rw [expand,Nat.cast_add_one]
    linarith only [ih',v,mul_le_mul_of_nonneg_left hg (show 0≤2*Real.pi*c by positivity)]

theorem capped_transform {a L H : ℕ} {c : ℝ} (lp : 0 < L) (fit : L ≤ H) (cp : 0≤c)
    (cap : ∀ m ∈ Ico L H,sine a m ≤ c*m) :
    transform a L H ≤ 2*Real.pi*c*(log H-log L) := weighted_cap _ lp fit cp cap

#print axioms telescope
#print axioms capped_transform

end LocalLegendre.BlockTrace.HalfHaar.Dilation
