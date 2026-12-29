import Conjectures.Goldbach.LocalLegendreDilationMirror

/-! Replace the entire prime transform by the signed composite measurements
on the aligned grid, so isolated spikes need not be controlled. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation

def gridSignal (N W m : ℕ) :=
  compositeSine (N^2) (gridWidth (N^2) m (bins N) W) W

def gridTransform (N W : ℕ) : ℝ :=
  ∑m∈Ico (2*N) (terminal N),slope m*gridSignal N W m

theorem grid_signal_error {N m W : ℕ} (hn : 2≤N) (lg : 1≤log (N:ℝ)) (wp : 0 < W)
    (room : bins N*W≤2*N) (mn : 2*N ≤ m) :
    |sine (N^2) m-gridSignal N W m| ≤ (m:ℝ)/(256*(log N)^2) := by
  let Q := gridStep m (bins N) W
  let k := gridWidth (N^2) m (bins N) W
  have cap := Nat.le_ceil (4096*log (N:ℝ))
  change 4096*log (N:ℝ)≤bins N at cap
  have b2 : 2≤bins N := by exact_mod_cast (show (2:ℝ)≤(bins N:ℝ) by linarith only [cap,lg])
  obtain ⟨dv,fit,near,low,_⟩ := grid_spec (a:=N^2) b2 wp (room.trans mn)
  change Q ∣ 2*N^2+k at dv
  change k ≤ m at fit
  change m-k<Q at near
  change bins N*Q ≤ m at low
  have twice := (Nat.mul_le_mul_right Q b2).trans low
  have wr := Nat.mul_le_mul_right W b2
  have wa : W ≤ N^2 := by nlinarith only [room,wr,Nat.le_self_pow (by decide : 2≠0) N]
  have close : (m:ℝ)-k ≤ m/(4096*log N) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have near' := Nat.cast_le (α:=ℝ) |>.mpr near.le
    rw [Nat.cast_sub fit] at near'
    have low' : (bins N:ℝ)*Q ≤ m := by exact_mod_cast low
    have v := mul_le_mul near' cap (by positivity) (by positivity)
    linarith only [v,low']
  change |sine (N^2) m-compositeSine (N^2) k W| ≤ _
  rw [←prime_eq_composite wp wa (by omega : 0 < k)
    ((dvd_mul_right W (2^(gridExponent m (bins N) W))).trans dv)]
  exact nearby_error hn (by omega) (by omega) fit close

theorem grid_aggregate_error : ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → bins N*W≤2*N →
    |transform (N^2) (2*N) (terminal N)-gridTransform N W| ≤ 1/(32*log N) := by
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [endpoint_profile,(tendsto_log_atTop.comp nt).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with N data lg hn W wp room
  change 1≤log (N:ℝ) at lg
  have lp : 0<log (N:ℝ) := by linarith only [lg]
  obtain ⟨fit,_,width,_,_⟩ := data
  let g (m : ℕ) := |sine (N^2) m-gridSignal N W m|
  have cap (m : ℕ) (hm : m ∈ Ico (2*N) (terminal N)) : g m ≤ 1/(256*(log N)^2)*m :=
    (grid_signal_error hn lg wp room (mem_Ico.mp hm).1).trans_eq (by ring)
  have total := weighted_cap g (by omega : 0 < 2*N) fit (by positivity) cap
  have wid := mul_le_mul_of_nonneg_left width (show 0≤2*Real.pi*(1/(256*(log (N:ℝ))^2)) by positivity)
  have cutoff : 2*Real.pi*(1/(256*(log (N:ℝ))^2))*log N ≤ 1/(32*log N) := by
    field_simp; linarith only [pi_lt_four]
  apply le_trans _ (total.trans (wid.trans cutoff))
  rw [transform,gridTransform,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  apply sum_congr rfl; intro m hm
  rw [←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ slope m by unfold slope; positivity)]

theorem grid_density : ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → bins N*W≤2*N →
    7/(64*log N) ≤ Real.pi/N*rowPrimes N + gridTransform N W := by
  filter_upwards [aggregate_lower,grid_aggregate_error] with N source approx W wp room
  have v := (abs_le.mp (approx W wp room)).2
  linarith only [source,v,show 9/(64*log (N:ℝ))-1/(32*log N)=7/(64*log N) by ring]

theorem grid_implies_many : ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → bins N*W≤2*N →
    gridTransform N W ≤ 1/(16*log N) → 3*(N:ℝ)/(64*Real.pi*log N) ≤ rowPrimes N := by
  filter_upwards [grid_density,eventually_ge_atTop (2:ℕ)] with N den hn W wp room cap
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have v : 3/(64*log (N:ℝ))≤Real.pi/N*rowPrimes N := by
    linarith only [den W wp room,cap,show 7/(64*log (N:ℝ))-1/(16*log N)=3/(64*log N) by ring]
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp at v
  linarith only [v]

theorem fixed_modulus_fits {W : ℕ} (wp : 0 < W) : ∀ᶠ N : ℕ in atTop, bins N*W ≤ 2*N := by
  have wr : 0<(W:ℝ) := by exact_mod_cast wp
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound
    (show 0<1/(4096*(W:ℝ)) by positivity)
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [nt.eventually small,eventually_ge_atTop (max W 2)] with N sm hn
  have np : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  change ‖log (N:ℝ)‖ ≤ 1/(4096*(W:ℝ))*‖(N:ℝ)^(1:ℝ)‖ at sm
  rw [rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg np),abs_of_nonneg (by positivity : 0≤(N:ℝ))] at sm
  field_simp at sm
  have ceiling := Nat.ceil_lt_add_one (show 0≤4096*log (N:ℝ) by positivity [log_nonneg np])
  change (bins N:ℝ)<_ at ceiling
  have wn : (W:ℝ)≤N := by exact_mod_cast (show W≤N by omega)
  exact_mod_cast (show (bins N:ℝ)*W ≤ 2*N by nlinarith only [mul_le_mul_of_nonneg_right ceiling.le wr.le,sm,wn])

#print axioms grid_aggregate_error
#print axioms grid_implies_many
#print axioms fixed_modulus_fits
/-- All integer widths in the intersection of an exponent block and an
aligned grid cell give the very same composite sum. -/
theorem grid_cell {a m k e B W : ℕ} (bp : 0 < B) (wp : 0 < W)
    (lo : B*(W*2^e) ≤ m) (hi : m<2*B*(W*2^e)) (align : W*2^e ∣ 2*a+k)
    (left : k ≤ m) (right : m<k+W*2^e) : gridWidth a m B W=k := by
  let Q := W*2^e
  have bw : 0<B*W := by positivity
  have lo' : 2^e ≤ m/(B*W) := (Nat.le_div_iff_mul_le bw).mpr (by simpa [mul_assoc,mul_comm,mul_left_comm] using lo)
  have hi' : m/(B*W)<2^(e+1) := (Nat.div_lt_iff_lt_mul bw).mpr
    (by simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hi)
  have exponent : gridExponent m B W=e := Nat.log_eq_of_pow_le_of_lt_pow lo' hi'
  have rem : (2*a+m)%Q=m-k := by
    rw [show 2*a+m=(2*a+k)+(m-k) by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd align,zero_add,
      Nat.mod_mod,Nat.mod_eq_of_lt (show m-k<Q by dsimp [Q]; omega)]
  change m-((2*a+m)%(W*2^(gridExponent m B W)))=k
  rw [exponent,rem]; omega

theorem cell_weight {L U : ℕ} (lp : 0 < L) (fit : L≤U) :
    (∑m∈Ico L U,slope m)=2*Real.pi*(1/(L:ℝ)-1/U) := by
  induction U,fit using Nat.le_induction with
  | base => simp
  | succ U fit ih =>
    have up : 0<(U:ℝ) := by exact_mod_cast (show 0 < U by omega)
    rw [sum_Ico_succ_top fit,ih,slope]; push_cast; field_simp; ring

theorem cell_contribution {N W e k L U : ℕ} (bp : 0<bins N) (wp : 0 < W)
    (lp : 0 < L) (fit : L≤U) (lo : bins N*(W*2^e)≤L) (hi : U≤2*bins N*(W*2^e))
    (align : W*2^e ∣ 2*N^2+k) (left : k≤L) (right : U≤k+W*2^e) :
    (∑m∈Ico L U,slope m*gridSignal N W m)=
      2*Real.pi*(1/(L:ℝ)-1/U)*compositeSine (N^2) k W := by
  rw [←cell_weight lp fit,sum_mul]
  apply sum_congr rfl; intro m hm
  obtain ⟨lm,mu⟩ := mem_Ico.mp hm
  rw [gridSignal,grid_cell bp wp (lo.trans lm) (mu.trans_le hi) align (left.trans lm) (mu.trans_le right)]

#print axioms cell_contribution

end LocalLegendre.BlockTrace.HalfHaar.Dilation
