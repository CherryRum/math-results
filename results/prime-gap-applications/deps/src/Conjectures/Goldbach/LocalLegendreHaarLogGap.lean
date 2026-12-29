import Conjectures.Goldbach.LocalLegendreHaarFourth

/-! Explicit comparison between an unconditional upper bound for the local
fourth moment and the level that a large empty square would require. -/
noncomputable section
open Real Finset Filter
namespace LocalLegendre.BlockTrace.HalfHaar

theorem reach_cap {N h : ℕ} (hn : 4≤N) (nh : N≤h) (hi : h≤N^3) :
    (reach ((h:ℝ)/(96*(log N)^2)):ℝ)+1 ≤ 2*h/log N := by
  let l := log (N:ℝ)
  let t := (h:ℝ)/(96*l^2)
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have l4 := log_le_log (by norm_num : 0<(2:ℝ)^2) (show (2:ℝ)^2≤N by exact_mod_cast hn)
  rw [log_pow] at l4
  have l1 : 1≤l := by dsimp [l]; norm_num at l4; linarith only [l4,log_two_gt_d9]
  have lp : 0<l := by linarith
  have tp : 0<t := div_pos hp (by positivity)
  have th : t≤h := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) l1) hp.le,hp.le]
  have lg := log_le_log tp th
  have lh : log (h:ℝ)≤3*l := by
    have v := log_le_log hp (show (h:ℝ)≤(N:ℝ)^3 by exact_mod_cast hi)
    rw [log_pow] at v; exact_mod_cast v
  have hlog : l≤log (h:ℝ) := log_le_log np (by exact_mod_cast nh)
  have lin : l≤h := (log_le_sub_one_of_pos np).trans (by
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr nh])
  have wh : (reach t:ℝ)≤(h:ℝ)/l := by
    by_cases pos : 0≤log t
    · have ub : (reach t:ℝ)≤t*log t/16 := Nat.floor_le (by positivity)
      have alg : t*(3*l)/16=(h:ℝ)/(512*l) := by dsimp [t]; field_simp; ring
      have less := mul_le_mul_of_nonneg_left (lg.trans lh) tp.le
      apply ub.trans
      calc t*log t/16 ≤ t*(3*l)/16 := by linarith only [less]
           _ = _ := alg
           _ ≤ _ := div_le_div_of_nonneg_left hp.le lp (by linarith only [lp])
    · have zero : reach t=0 := Nat.floor_eq_zero.mpr (by
        have := mul_nonpos_of_nonneg_of_nonpos tp.le (le_of_not_ge pos); linarith)
      rw [zero,Nat.cast_zero]; positivity
  have win : ((reach t:ℝ)+1)≤2*(h:ℝ)/l := by
    have one : 1≤(h:ℝ)/l := (one_le_div lp).mpr lin
    rw [mul_div_assoc]
    linarith only [one,wh]
  exact win

theorem fourth_cap {N h : ℕ} (hn : 4≤N) (nh : N≤h) (hi : h≤N^3) (a : ℕ) :
    localMoment 4 a h (reach ((h:ℝ)/(96*(log N)^2))) ≤ 32*(h:ℝ)^5/(log N)^5 := by
  let l := log (N:ℝ)
  let t := (h:ℝ)/(96*l^2)
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp : 0<l := log_pos (by exact_mod_cast (show 1<N by omega))
  have hlog : l≤log (h:ℝ) := log_le_log np (by exact_mod_cast nh)
  have win := reach_cap hn nh hi
  have each (i : ℕ) (_ : i∈range (reach t+1)) :
      (max 0 (detail (a+i) h:ℝ))^4 ≤ (2*(h:ℝ)/l)^4 := by
    have cap := (interval_upper (a+i+h) h (by omega)).trans
      (div_le_div_of_nonneg_left (by positivity) lp hlog)
    apply pow_le_pow_left₀ (le_max_left ..)
    apply max_le (by positivity)
    simp only [detail,Int.cast_sub,Int.cast_natCast]
    linarith only [cap,Nat.cast_nonneg (α:=ℝ) (shortCount (a+i) h)]
  apply (sum_le_sum each).trans
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  calc _ ≤ (2*(h:ℝ)/l)*(2*(h:ℝ)/l)^4 := mul_le_mul_of_nonneg_right win (by positivity)
       _ = _ := by ring

theorem empty_forces_fourth_log {α : ℝ} (ha : 1/6<α) (ha' : α<1) :
    ∀ᶠ N : ℕ in atTop, rowPrimes N=0 →
      ∃ j a : ℕ, (a=N^2 ∨ a=N^2+N) ∧ (span N j:ℝ)≤3*(N:ℝ)^α*N ∧
        let h := (span N j:ℝ)
        fourthConstant*h^5/(log N)^9 ≤ localMoment 4 a (span N j) (reach (h/(96*(log N)^2))) := by
  filter_upwards [empty_forces_local_moment 4 ha ha',eventually_ge_atTop (2:ℕ)] with N force hn
  intro empty
  obtain ⟨j,a,start,size,low⟩ := force empty
  refine ⟨j,a,start,size,?_⟩
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  apply le_trans _ low
  dsimp [fourthConstant]
  apply le_of_eq
  field_simp [lp.ne']; ring

#print axioms fourth_cap
#print axioms empty_forces_fourth_log
end LocalLegendre.BlockTrace.HalfHaar
