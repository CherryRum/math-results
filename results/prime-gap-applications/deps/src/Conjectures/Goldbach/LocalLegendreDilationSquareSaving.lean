import Conjectures.Goldbach.LocalLegendreDilationSquarefree
import Conjectures.Goldbach.QuarticSquareSlice
import Conjectures.Goldbach.LocalLegendreDilationAggregate

/-! A power saving for squarefree numbers, uniform in the wheel. Hence
nonsquarefree composites can be discarded in the aligned transform. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail

theorem power_saving_of_card {c : ℝ} (cp : 0<c) {N k W : ℕ}
    (np : 0 < N) (wp : 0 < W) (nk : N≤k) (kk : k≤N^2)
    (cnt : (W.divisors.card:ℝ)≤c*(N:ℝ)^(1/8:ℝ)) :
    |squarefreeSine (N^2) k W| * (N:ℝ)^(1/8:ℝ) ≤ 3*(c+2)*k := by
  have nr : 0<(N:ℝ) := by exact_mod_cast np
  have n1 : 1≤(N:ℝ) := by exact_mod_cast np
  let R := (N:ℝ)^(1/8:ℝ)
  let V := (k:ℝ)/N
  let B := ⌈2*R^6⌉₊
  have r1 : 1≤R := one_le_rpow n1 (by norm_num)
  have rp : 0<R := zero_lt_one.trans_le r1
  have v1 : 1≤V := (one_le_div nr).mpr (by exact_mod_cast nk)
  have vp : 0<V := zero_lt_one.trans_le v1
  have identity : R^8=(N:ℝ) := by dsimp [R]; rw [←rpow_mul_natCast nr.le]; norm_num
  have bLo : 2*R^6≤B := Nat.le_ceil _
  have bUp : (B:ℝ)≤3*R^6 := by
    have ceil := Nat.ceil_lt_add_one (show 0≤2*R^6 by positivity)
    change (B:ℝ)<_ at ceil
    linarith only [ceil,one_le_pow₀ r1 (n:=6)]
  have cut : N^2+k≤B^3 := by
    have v := pow_le_pow_left₀ (by positivity : 0≤2*R^6) bLo 3
    have n2 : R^16=(N:ℝ)^2 := by rw [show 16=8*2 by decide,pow_mul,identity]
    have more : R^16≤R^18 := pow_le_pow_right₀ r1 (by decide)
    have kr : (k:ℝ)≤(N:ℝ)^2 := by exact_mod_cast kk
    exact_mod_cast (show (N:ℝ)^2+k≤(B:ℝ)^3 by nlinarith only [v,n2,more,kr,sq_nonneg (N:ℝ)])
  have bound := squarefree_bound np wp cut
  change (W.divisors.card:ℝ) ≤ c*R at cnt
  have floor : ((k/N:ℕ):ℝ)≤V := (le_div_iff₀ nr).mpr (by exact_mod_cast Nat.div_mul_le_self k N)
  have rv := mul_le_mul_of_nonneg_right r1 vp.le
  have cr := mul_le_mul_of_nonneg_left v1 (show 0≤c*R by positivity)
  have term : (W.divisors.card:ℝ)+(k/N:ℕ)+1 ≤ (c+2)*R*V := by
    nlinarith only [cnt,floor,rv,cr,v1]
  have all := mul_le_mul bUp term (show 0≤(W.divisors.card:ℝ)+(k/N:ℕ)+1 by positivity) (by positivity)
  have fin := mul_le_mul_of_nonneg_right (bound.trans all) rp.le
  change |squarefreeSine (N^2) k W| *R≤_
  apply fin.trans_eq
  calc 3*R^6*((c+2)*R*V)*R = 3*(c+2)*(R^8*V) := by ring
       _ = _ := by rw [identity]; dsimp [V]; field_simp

theorem power_saving : ∃ C : ℝ, 0<C ∧ ∀ {N k W : ℕ}, 0 < W → W≤N → N≤k → k≤N^2 →
    |squarefreeSine (N^2) k W| * (N:ℝ)^(1/8:ℝ) ≤ C*k := by
  obtain ⟨c,cp,divs⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (1/8) (by norm_num)
  refine ⟨3*(c+2),by positivity,?_⟩
  intro N k W wp wn nk kk
  exact power_saving_of_card cp (wp.trans_le wn) wp nk kk ((divs W).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le (α:=ℝ) |>.mpr wn) (by norm_num)) cp.le))

private theorem convert_saving {η C : ℝ} (ep : 0<η) (cp : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀ (x : ℝ) (k : ℕ), x*(N:ℝ)^(1/8:ℝ)≤C*k →
      x ≤ η*k/(log N)^2 := by
  have small := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/8)).bound (div_pos ep cp)
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [nt.eventually small,eventually_ge_atTop (2:ℕ)] with N sm hn x k bound
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have nr : 0<(N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have rp : 0<(N:ℝ)^(1/8:ℝ) := rpow_pos_of_pos nr _
  change ‖(log (N:ℝ))^(2:ℝ)‖ ≤ η/C*‖(N:ℝ)^(1/8:ℝ)‖ at sm
  rw [show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),abs_of_pos rp] at sm
  have first := (le_div_iff₀ rp).mpr bound
  have coeff : C*(log (N:ℝ))^2≤η*((N:ℝ)^(1/8:ℝ)) := by
    field_simp at sm
    linarith only [sm]
  apply first.trans
  apply (div_le_div_iff₀ rp (sq_pos_of_pos lp)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg (α:=ℝ) k)]

theorem squarefree_negligible {η : ℝ} (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ {k W : ℕ}, 0 < W → W≤N → N≤k → k≤N^2 →
      |squarefreeSine (N^2) k W| ≤ η*k/(log N)^2 := by
  obtain ⟨C,cp,bound⟩ := power_saving
  filter_upwards [convert_saving ep cp] with N decay k W wp wn nk kk
  exact decay _ k (bound wp wn nk kk)

theorem sparse_negligible {η : ℝ} (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ {k W : ℕ}, 0 < W → (W.divisors.card:ℝ)≤(N:ℝ)^(1/8:ℝ) →
      N≤k → k≤N^2 → |squarefreeSine (N^2) k W| ≤ η*k/(log N)^2 := by
  filter_upwards [convert_saving ep (C:=9) (by norm_num),eventually_ge_atTop (1:ℕ)] with N decay hn k W wp cnt nk kk
  apply decay
  simpa only [one_mul,show (3:ℝ)*(1+2)=9 by norm_num] using
    power_saving_of_card (c:=1) (by norm_num) hn wp nk kk (by simpa using cnt)

#print axioms power_saving
#print axioms squarefree_negligible
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail
