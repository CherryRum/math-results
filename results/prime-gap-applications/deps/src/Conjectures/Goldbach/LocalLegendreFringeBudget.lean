import Conjectures.Goldbach.LocalLegendreWindowFringe

/-! Uniform edge control from Brun–Titchmarsh, with explicit starting point.
The estimate uses only the primes just outside a hypothetical empty row. -/
noncomputable section
open Finset Real
namespace LocalLegendre.BlockTrace
open AnalyticNumberTheory.SieveMethods

theorem interval_upper (a J : ℕ) (hj : 2≤J) :
    (shortCount a J:ℝ)≤2*J/log J := by
  have rep : shortCount a J=(a+J).primeCounting-a.primeCounting := FactorCensus.strip_card ..
  rw [rep,Nat.cast_sub (Nat.monotone_primeCounting (Nat.le_add_right ..))]
  have bt := brun_titchmarsh_primeCounting (x:=(a:ℝ)) (Nat.cast_nonneg a)
    (show 1<(J:ℝ) by exact_mod_cast (show 1<J by omega))
  simpa only [←Nat.cast_add,Nat.floor_natCast] using bt

theorem eighth_cap {N : ℕ} (hn : 6561≤N) (a : ℕ) :
    (shortCount a (N/8):ℝ)≤(N:ℝ)/log N/3 := by
  let J := N/8
  have j2 : 2≤J := by dsimp [J]; omega
  have j9 : (N:ℝ)≤9*(J:ℝ) := by exact_mod_cast (show N≤9*J by dsimp [J]; omega)
  have j8 : 8*(J:ℝ)≤N := by exact_mod_cast (show 8*J≤N by dsimp [J]; omega)
  have n1 : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have jp := log_pos (show 1<(J:ℝ) by exact_mod_cast (show 1<J by omega))
  have np := log_pos n1
  have lognine := log_le_log (by norm_num : (0:ℝ)<9^4)
    (show (9:ℝ)^4≤N by exact_mod_cast hn)
  rw [log_pow] at lognine
  norm_num only [Nat.cast_ofNat] at lognine
  have split := log_le_log (zero_lt_one.trans n1) j9
  rw [log_mul (by norm_num) (by positivity : (J:ℝ)≠0)] at split
  have logs : 3*log N≤4*log J := by linarith only [split,lognine]
  have cap := interval_upper a J j2
  apply cap.trans
  apply (div_le_iff₀ jp).mpr
  field_simp [np.ne']
  nlinarith only [mul_le_mul_of_nonneg_right j8 np.le,mul_le_mul_of_nonneg_left logs (Nat.cast_nonneg N)]

/-- For the same H and center as the interior-only 8/27 certificate,
the admissible variance threshold increases to 25/81. -/
theorem improved_log_budget {N K : ℕ} (hn : 6561≤N) :
    let H := N+N/3+1
    let μ := (H:ℝ)/(2*log N)
    blockEnergy N K H μ<25*(N:ℝ)^3/(81*(log N)^2) →
      ∀ i∈range K, 0<rowPrimes (N+i) := by
  intro H μ budget
  let t := (N:ℝ)/log N
  have fit : H≤2*N := by dsimp [H]; omega
  have jh : N/8≤H := by dsimp [H]; omega
  have hlow : 4*(N:ℝ)≤3*H := by exact_mod_cast (show 4*N≤3*H by dsimp [H]; omega)
  have mlow : 2*(N:ℝ)≤3*(2*N+1-H:ℕ) := by exact_mod_cast (show 2*N≤3*(2*N+1-H) by dsimp [H]; omega)
  have jlow : (N:ℝ)≤9*(N/8:ℕ) := by exact_mod_cast (show N≤9*(N/8) by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast (show 1<N by omega))
  have tp : 0≤t := div_nonneg (Nat.cast_nonneg _) lp.le
  have cen : 2*t/3≤μ := by dsimp [t,μ]; field_simp [lp.ne']; linarith
  apply fringe_test (V:=t/3) fit jh (fun i _ => eighth_cap hn _) (budget.trans_le ?_)
  have pos : 0≤μ-t/3 := by linarith
  rw [max_eq_right (show 0≤μ by linarith),max_eq_right pos]
  have core := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0≤2*t/3 by positivity) cen 2)
    (Nat.cast_nonneg (2*N+1-H))
  have edge := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0≤t/3 by positivity)
    (show t/3≤μ-t/3 by linarith) 2) (Nat.cast_nonneg (N/8))
  have scale : 25*(N:ℝ)^3/(81*(log N)^2)=(25/81)*N*t^2 := by dsimp [t]; ring
  rw [scale]
  nlinarith only [core,edge,mul_le_mul_of_nonneg_right mlow (sq_nonneg t),
    mul_le_mul_of_nonneg_right jlow (sq_nonneg t)]

/-- At full window length the interior-only cost is exactly t² at the first
row. The right edge alone adds at least (4N/81)t². -/
theorem full_window_budget {N K : ℕ} (hn : 6561≤N) :
    let t := (N:ℝ)/log N
    blockEnergy N K (2*N) t<(1+4*(N:ℝ)/81)*t^2 →
      ∀ i∈range K, 0<rowPrimes (N+i) := by
  intro t budget
  have tp : 0≤t := div_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast (show 1≤N by omega)))
  apply fringe_test (V:=t/3) le_rfl (show N/8≤2*N by omega) (fun i _ => eighth_cap hn _) (budget.trans_le ?_)
  have jlow : (N:ℝ)≤9*(N/8:ℕ) := by exact_mod_cast (show N≤9*(N/8) by omega)
  rw [show 2*N+1-2*N=1 by omega,max_eq_right tp,max_eq_right (show 0≤t-t/3 by linarith)]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right jlow (sq_nonneg t)]

#print axioms improved_log_budget
#print axioms full_window_budget
end LocalLegendre.BlockTrace
