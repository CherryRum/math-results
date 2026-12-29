import Conjectures.Goldbach.LocalLegendreDilationRoute

/-! A detected first harmonic persists under short changes of width. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation

theorem width_change {k m : ℕ} (kp : 0 < k) (fit : k ≤ m) (a : ℕ) :
    |sine a m-sine a k| ≤ (2*Real.pi*((m:ℝ)-k)/m)*shortCount a m := by
  let W : ℝ := 2*Real.pi*((m:ℝ)-k)/m
  let F (n i : ℕ) := if (a+(i+1)).Prime then -sin (theta (i+1) n) else 0
  let I (i : ℕ) := if (a+(i+1)).Prime then (1:ℝ) else 0
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have mr : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have km : (k:ℝ)≤ m := by exact_mod_cast fit
  have wpos : 0≤W := by unfold W; positivity
  have common (i : ℕ) (hi : i∈range k) : |F m i-F k i|≤W*I i := by
    dsimp only [F,I]; by_cases pr : (a+(i+1)).Prime
    · simp only [pr,ite_true,mul_one,neg_sub_neg]
      have ri : (i:ℝ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hi))
      have eqn : theta (i+1) k-theta (i+1) m=W*((i:ℝ)+1)/k := by
        unfold theta W; push_cast; field_simp
      have lip := abs_sin_sub_sin_le (theta (i+1) k) (theta (i+1) m)
      rw [eqn,abs_of_nonneg (div_nonneg (mul_nonneg wpos (by positivity)) kr.le)] at lip
      exact lip.trans ((div_le_iff₀ kr).mpr (mul_le_mul_of_nonneg_left ri wpos))
    · simp [pr]
  have extra (j : ℕ) (hj : j∈range (m-k)) : |F m (k+j)|≤W*I (k+j) := by
    dsimp only [F,I]; by_cases pr : (a+(k+j+1)).Prime
    · simp only [pr,ite_true,mul_one,abs_neg]
      have ri : ((k+j+1:ℕ):ℝ) ≤ m := by exact_mod_cast (show k+j+1≤ m by have := mem_range.mp hj; omega)
      have ri' : (k:ℝ)≤((k+j+1:ℕ):ℝ) := by exact_mod_cast (show k≤k+j+1 by omega)
      have eqn : 2*Real.pi-theta (k+j+1) m=2*Real.pi*((m:ℝ)-(k+j+1:ℕ))/m := by unfold theta; field_simp
      have lip := abs_sin_sub_sin_le (2*Real.pi) (theta (k+j+1) m)
      rw [sin_two_pi,zero_sub,abs_neg,eqn,abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ri)) mr.le)] at lip
      exact lip.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left ri' _) (show 0≤2*Real.pi by positivity)) mr.le)
    · simp [pr]
  have v := (abs_sum_le_sum_abs _ _).trans (sum_le_sum common)
  have z := (abs_sum_le_sum_abs _ _).trans (sum_le_sum extra)
  rw [←mul_sum] at v z
  change |(∑i∈range m,F m i)-(∑i∈range k,F k i)| ≤ W*shortCount a m
  rw [read_count]; change _≤W*(∑i∈range m,I i)
  have split (f : ℕ → ℝ) : ∑i∈range m, f i=(∑i∈range k,f i)+∑j∈range (m-k),f (k+j) := by
    conv_lhs => rw [←Nat.add_sub_of_le fit]
    exact sum_range_add ..
  rw [split (F m),split I,show ∀x y z:ℝ,x+y-z=(x-z)+y by intros; ring,←sum_sub_distrib,mul_add]
  exact (abs_add_le ..).trans (add_le_add v z)

theorem nearby_error {N m k : ℕ} (hn : 2≤N) (nm : N ≤ m) (kp : 0 < k) (fit : k ≤ m)
    (near : (m:ℝ)-k ≤ m/(4096*log N))
    : |sine (N^2) m-sine (N^2) k| ≤ (m:ℝ)/(256*(log N)^2) := by
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have mr : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have km : (k:ℝ)≤ m := by exact_mod_cast fit
  have lm := log_le_log np (Nat.cast_le (α:=ℝ) |>.mpr nm)
  have cnt := (interval_upper (N^2) m (by omega)).trans (div_le_div_of_nonneg_left (by positivity) lp lm)
  have jump := width_change kp fit (N^2)
  have prod := mul_le_mul_of_nonneg_left cnt (show 0≤2*Real.pi*((m:ℝ)-k)/m by positivity)
  have alg : 2*Real.pi*((m:ℝ)-k)/m*(2*m/log N)=4*Real.pi/log N*((m:ℝ)-k) := by field_simp; ring
  rw [alg] at prod
  have upper := mul_le_mul_of_nonneg_left near (show 0≤4*Real.pi/log N by positivity)
  have gap : 4*Real.pi/log N*((m:ℝ)/(4096*log N)) ≤ (m:ℝ)/(256*(log N)^2) := by
    field_simp; linarith only [pi_lt_four]
  exact jump.trans (prod.trans (upper.trans gap))

theorem nearby_survives {N m k : ℕ} (hn : 2≤N) (nm : N ≤ m) (kp : 0 < k) (fit : k ≤ m)
    (near : (m:ℝ)-k ≤ m/(4096*log N))
    (signal : (m:ℝ)/(64*(log N)^2)<sine (N^2) m) :
    (k:ℝ)/(128*(log N)^2)<sine (N^2) k := by
  have km : (k:ℝ)≤ m := by exact_mod_cast fit
  have jump := (abs_le.mp (nearby_error hn nm kp fit near)).2
  have small := div_le_div_of_nonneg_right km (show 0≤128*(log (N:ℝ))^2 by positivity)
  linarith only [jump,signal,small,
    show (m:ℝ)/(64*(log N)^2)=2*((m:ℝ)/(128*(log N)^2)) by ring,
    show (m:ℝ)/(256*(log N)^2)≤(m:ℝ)/(128*(log N)^2) by
      rw [show (m:ℝ)/(128*(log N)^2)=2*((m:ℝ)/(256*(log N)^2)) by ring]; linarith only [show 0≤(m:ℝ)/(256*(log N)^2) by positivity]]

#print axioms width_change
#print axioms nearby_survives
end LocalLegendre.BlockTrace.HalfHaar.Dilation
