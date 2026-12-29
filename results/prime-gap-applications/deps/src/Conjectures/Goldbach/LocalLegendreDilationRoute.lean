import Conjectures.Goldbach.LocalLegendreDilation
import Conjectures.Goldbach.LocalLegendreTentBulk

/-! The outer prime supply gives a fixed-endpoint single-harmonic test.
The trigonometric phase counts positions from one, including the right endpoint. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation

theorem read_count (a M : ℕ) :
    (shortCount a M:ℝ)=∑i∈range M,if (a+(i+1)).Prime then (1:ℝ) else 0 := by
  have value := congrArg Complex.re (Spectrum.window a M)
  simp only [Complex.natCast_re,Complex.re_sum] at value
  rw [value]; apply sum_congr rfl; intro r _
  rw [show a+1+r=a+(r+1) by omega]
  by_cases pr : (a+(r+1)).Prime <;> simp [Spectrum.bit,pr]

theorem inner_upper {M : ℕ} (mp : 0 < M) (a : ℕ) :
    mass a M ≤ 2*Real.pi/M*shortCount a M := by
  rw [read_count,mul_sum]
  apply sum_le_sum; intro i _
  by_cases pr : (a+(i+1)).Prime
  · simp only [pr,ite_true,mul_one]
    have lip := abs_cos_sub_cos_le 0 (theta (i+1) M)
    have pos : 0≤theta (i+1) M := by unfold theta; positivity
    rw [cos_zero,zero_sub,abs_neg,abs_of_nonneg pos] at lip
    apply (div_le_div_of_nonneg_right ((le_abs_self _).trans lip) (by positivity)).trans_eq
    unfold theta; push_cast; field_simp
  · simp [pr]

set_option maxHeartbeats 600000 in
theorem middle_lower {H : ℕ} (hp : 0 < H) (a : ℕ) :
    (shortCount (a+H) H:ℝ)/(2*H) ≤ mass a (4*H) := by
  let f (i : ℕ) := if (a+(i+1)).Prime then (1-cos (theta (i+1) (4*H)))/(i+1:ℕ) else 0
  have nn (i : ℕ) : 0≤f i := by
    dsimp only [f]; split
    · exact div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)
    · exact le_rfl
  have hr : 0<(H:ℝ) := by exact_mod_cast hp
  have each (i : ℕ) (hi : i∈range H) :
      (if (a+H+(i+1)).Prime then (1:ℝ) else 0)/(2*H) ≤ f (H+i) := by
    have fit := mem_range.mp hi
    have rn : H+i+1≤2*H := by omega
    let x := theta (H+i+1) (4*H)
    have form : x=Real.pi*(H+i+1)/(2*H) := by unfold x theta; push_cast; field_simp; ring
    have lo : Real.pi/2≤x := by
      rw [form,le_div_iff₀ (by positivity)]; nlinarith only [pi_pos,mul_nonneg pi_pos.le (Nat.cast_nonneg (α:=ℝ) i)]
    have up : x≤Real.pi := by
      rw [form,div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast rn) pi_pos.le
    have cs := cos_nonpos_of_pi_div_two_le_of_le lo (by linarith only [up,pi_pos])
    dsimp only [f]; rw [show a+(H+i+1)=a+H+(i+1) by omega]
    by_cases pr : (a+H+(i+1)).Prime
    · simp only [pr,ite_true]
      have pos : 0 < ((H+i+1:ℕ):ℝ) := by positivity
      have den : ((H+i+1:ℕ):ℝ) ≤ 2*H := by exact_mod_cast rn
      apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) pos den).trans
      exact div_le_div_of_nonneg_right (by linarith only [cs] : 1≤1-cos x) (by positivity)
    · simp [pr]
  have main := sum_le_sum each
  rw [←sum_div,←read_count] at main
  change _ ≤ ∑i∈range (4*H), f i
  rw [show 4*H=H+(H+2*H) by omega,sum_range_add,sum_range_add]
  linarith only [main,sum_nonneg (s:=range H) (fun i _ => nn i),
    sum_nonneg (s:=range (2*H)) (fun i _ => nn (H+(H+i)))]

def terminal (N : ℕ) := 4*span N (outerDepth N)

theorem endpoint_profile : ∀ᶠ N : ℕ in atTop,
    2*N ≤ terminal N ∧ (terminal N:ℝ)≤512*(N:ℝ)^(1/5:ℝ)*N ∧
    log (terminal N)-log (2*N:ℕ) ≤ log N ∧
    5/(32*log N) ≤ mass (N^2) (terminal N) ∧
    (2*Real.pi)^2/(2*N) ≤ 1/(64*log N) := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound (by norm_num : (0:ℝ)<1/2048)
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [outer_profile_with_interval,nt.eventually small,(tendsto_log_atTop.comp nt).eventually_ge_atTop 4,
    eventually_ge_atTop (2:ℕ)] with N data small lg hn
  let d := outerDepth N
  let H := span N d
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have nh : N≤H := by simpa [H,span] using Nat.mul_le_mul_right N (Nat.one_le_pow d 2 (by decide))
  have hp : 0 < H := by omega
  have hr : 0<(H:ℝ) := by exact_mod_cast hp
  have lpos := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  change 4 ≤ log (N:ℝ) at lg
  obtain ⟨depth,size,_,count⟩ := data
  change (d:ℝ)<_ at depth
  change (H:ℝ)≤_ at size
  change (5/16)*(H:ℝ)/log N ≤ shortCount (N^2+H) H at count
  change 2*N ≤ 4*H ∧ ((4*H:ℕ):ℝ)≤_ ∧ log ((4*H:ℕ):ℝ)-log ((2*N:ℕ):ℝ)≤_ ∧
    _ ≤ mass (N^2) (4*H) ∧ _
  refine ⟨by omega,by push_cast; linarith only [size],?_,?_,?_⟩
  · have form : (H:ℝ)=(2:ℝ)^d*N := by simp [H,span]
    push_cast
    rw [form,show (4:ℝ)=2^2 by norm_num,log_mul (by norm_num) (by positivity),
      log_mul (by positivity) np.ne',log_mul (by norm_num) np.ne',log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    have l2 : log (2:ℝ) ≤ 1 := log_two_lt_d9.le.trans (by norm_num)
    nlinarith only [depth,lg,l2,mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) d)]
  · apply le_trans _ (middle_lower hp (N^2))
    rw [le_div_iff₀ (by positivity)]
    linarith only [count,show 5/(32*log N)*(2*(H:ℝ))=(5/16)*(H:ℝ)/log N by ring]
  · change ‖log (N:ℝ)‖ ≤ (1/2048)*‖(N:ℝ)^(1:ℝ)‖ at small
    rw [rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos np,abs_of_pos lpos] at small
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have num : (2*Real.pi)^2 ≤64 := by nlinarith only [pi_lt_four,pi_pos,mul_pos (by linarith only [pi_lt_four] : 0<4-Real.pi) (by linarith only [pi_pos] : 0<4+Real.pi)]
    nlinarith only [small,mul_le_mul_of_nonneg_right num (show 0≤64*log (N:ℝ) by positivity)]

/-- Endpoint supply minus the certified discretisation error. -/
theorem aggregate_lower : ∀ᶠ N : ℕ in atTop,
    9/(64*log N) ≤ Real.pi/N*rowPrimes N + transform (N^2) (2*N) (terminal N) := by
  filter_upwards [endpoint_profile,eventually_ge_atTop (2:ℕ)] with N data hn
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨fit,_,_,supply,error⟩ := data
  have disc := (abs_le.mp (telescope (by omega : 0 < 2*N) fit (N^2))).2
  have inn := inner_upper (by omega : 0 < 2*N) (N^2)
  change mass (N^2) (2*N) ≤ 2*Real.pi/((2*N:ℕ):ℝ)*rowPrimes N at inn
  push_cast at inn disc
  rw [show 2*Real.pi/(2*(N:ℝ))=Real.pi/N by ring] at inn
  have small : (2*Real.pi)^2*(1/(2*(N:ℝ))-1/terminal N)≤1/(64*log N) := by
    apply le_trans _ error
    have h := mul_nonneg (sq_nonneg (2*Real.pi)) (show 0≤1/(terminal N:ℝ) by positivity)
    linarith only [h,show (2*Real.pi)^2*(1/(2*(N:ℝ)))=(2*Real.pi)^2/(2*N) by ring]
  linarith only [small,disc,supply,inn,show 5/(32*log (N:ℝ))-1/(64*log N)=9/(64*log N) by ring]

theorem aggregate_implies_many : ∀ᶠ N : ℕ in atTop,
    transform (N^2) (2*N) (terminal N) ≤ 1/(8*log N) →
      (N:ℝ)/(64*Real.pi*log N) ≤ rowPrimes N := by
  filter_upwards [aggregate_lower,eventually_ge_atTop (2:ℕ)] with N lower hn cap
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have v : 1/(64*log (N:ℝ)) ≤ Real.pi/N*rowPrimes N := by
    linarith only [cap,lower,show 9/(64*log (N:ℝ))-1/(8*log N)=1/(64*log N) by ring]
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp at v
  linarith only [v]

theorem empty_forces_first_sine : ∀ᶠ N : ℕ in atTop,
    rowPrimes N=0 → ∃ m ∈ Ico (2*N) (terminal N), (m:ℝ)/(64*(log N)^2)<sine (N^2) m := by
  filter_upwards [aggregate_lower,endpoint_profile,eventually_ge_atTop (2:ℕ)] with N lower data hn empty
  obtain ⟨fit,_,width,_,_⟩ := data
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  simp only [empty,Nat.cast_zero,mul_zero,zero_add] at lower
  by_contra! cap
  have sum := capped_transform (c:=1/(64*(log N)^2)) (by omega : 0 < 2*N) fit (by positivity)
    (fun m hm => (cap m hm).trans_eq (by ring))
  have lim := mul_le_mul_of_nonneg_left width (show 0≤2*Real.pi*(1/(64*(log (N:ℝ))^2)) by positivity)
  have bound := lower.trans (sum.trans lim)
  have alg : 2*Real.pi*(1/(64*(log (N:ℝ))^2))*log N=(2*Real.pi)/(64*log N) := by field_simp
  rw [alg] at bound
  have v := (div_le_div_iff_of_pos_right (show 0<64*log (N:ℝ) by positivity)).mp bound
  linarith only [v,pi_lt_four]

#print axioms endpoint_profile
#print axioms aggregate_implies_many
#print axioms empty_forces_first_sine

end LocalLegendre.BlockTrace.HalfHaar.Dilation
