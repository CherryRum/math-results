import Conjectures.Goldbach.LocalLegendreDilationRoughCore

/-! Aggregate a width-independent arithmetic mask before taking absolute
values. Its complete first-harmonic sum is a difference of two positive
endpoint masses, with an error independent of the mask. -/
noncomputable section
open Finset Real
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation
open private term_error from Conjectures.Goldbach.LocalLegendreDilation

open Classical in
def maskedMass (keep : ℕ → Prop) (m : ℕ) : ℝ :=
  ∑i∈range m, if keep (i+1) then (1-cos (theta (i+1) m))/(i+1:ℕ) else 0

open Classical in
def maskedSine (keep : ℕ → Prop) (m : ℕ) : ℝ :=
  ∑i∈range m, if keep (i+1) then sin (theta (i+1) m) else 0

theorem masked_step {m : ℕ} (hm : 0 < m) (keep : ℕ → Prop) :
    |maskedMass keep (m+1)-maskedMass keep m-slope m*(-maskedSine keep m)| ≤ (2*Real.pi)^2/((m:ℝ)+1)^2 := by
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have last : theta (m+1) (m+1)=2*Real.pi := by unfold theta; push_cast; field_simp
  classical
  simp only [maskedMass,maskedSine,sum_range_succ _ m,last,cos_two_pi,sub_self,zero_div,ite_self,add_zero,
    ←sum_neg_distrib,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _i∈range m,(2*Real.pi)^2/((m:ℝ)*(m+1)^2) := ?_
       _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; field_simp
  apply sum_le_sum; intro i hi
  by_cases p : keep (i+1)
  · simpa only [p,ite_true] using term_error hm (Nat.zero_lt_succ i) (Nat.succ_le_of_lt (mem_range.mp hi))
  · simp only [p,ite_false,neg_zero,mul_zero,sub_self,abs_zero]; positivity

def maskedTransform (keep : ℕ → Prop) (L H : ℕ) : ℝ := ∑m∈Ico L H,slope m*(-maskedSine keep m)

theorem masked_telescope {L H : ℕ} (lp : 0 < L) (fit : L ≤ H) (keep : ℕ → Prop) :
    |maskedMass keep H-maskedMass keep L-maskedTransform keep L H| ≤ (2*Real.pi)^2*(1/(L:ℝ)-1/H) := by
  induction H,fit using Nat.le_induction with
  | base => simp [maskedTransform]
  | succ H fit ih =>
    have hp : 0<(H:ℝ) := by exact_mod_cast (show 0 < H by omega)
    have expand : maskedTransform keep L (H+1)=maskedTransform keep L H+slope H*(-maskedSine keep H) :=
      sum_Ico_succ_top fit _
    rw [expand,show maskedMass keep (H+1)-maskedMass keep L-(maskedTransform keep L H+slope H*(-maskedSine keep H))=
      (maskedMass keep H-maskedMass keep L-maskedTransform keep L H)+(maskedMass keep (H+1)-maskedMass keep H-slope H*(-maskedSine keep H)) by ring]
    apply (abs_add_le ..).trans
    apply (add_le_add ih (masked_step (by omega : 0 < H) keep)).trans
    push_cast
    have comp : 1/((H:ℝ)+1)^2 ≤ 1/H-1/(H+1) := by
      field_simp; nlinarith
    linarith only [mul_le_mul_of_nonneg_left comp (sq_nonneg (2*Real.pi)),
      show (2*Real.pi)^2/((H:ℝ)+1)^2=(2*Real.pi)^2*(1/((H:ℝ)+1)^2) by ring]


theorem masked_nonneg (keep : ℕ → Prop) (m : ℕ) : 0 ≤ maskedMass keep m := by
  apply sum_nonneg; intro i _
  split
  · exact div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)
  · exact le_rfl

theorem masked_partition (keep drop : ℕ → Prop) (m : ℕ) :
    maskedMass keep m=maskedMass (fun r => keep r ∧ ¬drop r) m+
      maskedMass (fun r => keep r ∧ drop r) m := by
  classical
  unfold maskedMass; rw [←sum_add_distrib]; apply sum_congr rfl; intro i _
  by_cases h : keep (i+1) <;> by_cases d : drop (i+1) <;> simp [h,d]

/-- Removing any fixed class costs only its mass at the small endpoint.
No estimate of that class at the far endpoint is required. -/
theorem endpoint_removal (keep drop : ℕ → Prop) (L H : ℕ) :
    maskedMass keep L-maskedMass keep H ≤
      maskedMass (fun r => keep r ∧ ¬drop r) L-maskedMass (fun r => keep r ∧ ¬drop r) H+
      maskedMass (fun r => keep r ∧ drop r) L := by
  rw [masked_partition keep drop L,masked_partition keep drop H]
  linarith only [masked_nonneg (fun r => keep r ∧ drop r) H]

#print axioms masked_telescope
#print axioms endpoint_removal
end LocalLegendre.BlockTrace.HalfHaar.Dilation
