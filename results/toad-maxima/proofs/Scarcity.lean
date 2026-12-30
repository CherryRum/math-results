import Forward
import A111252

/-!
Unconditional application of the dyadic analytic estimate already used in
the A111252 project. Only the auxiliary estimates, not its catalogue theorem,
enter this proof.
-/

namespace Toad
open Real Finset Filter AnalyticNumberTheory.PrimeDistribution
open LocalLegendre.Spectral LocalLegendre.Hybrid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

private lemma geometry {X M N : ℕ} (hN : N = X.sqrt)
    (hn : 6 ≤ N) (hm : M ∈ Icc X (2*X)) :
    (N:ℝ)^2 ≤ M ∧ (M:ℝ) + N ≤ 4*(N:ℝ)^2 ∧ N ≤ M.sqrt := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hm
  have sl : N^2 ≤ X := by rw [hN]; exact Nat.sqrt_le' X
  have su : X < (N+1)^2 := (Nat.sqrt_lt').mp (by omega)
  refine ⟨by exact_mod_cast sl.trans lo, ?_, Nat.le_sqrt'.mpr (sl.trans lo)⟩
  exact_mod_cast (show M + N ≤ 4*N^2 by nlinarith)

private lemma large {M N t : ℕ} (hn : 6 ≤ N)
    (l : (N:ℝ)^2 ≤ M) (u : (M:ℝ) + N ≤ 4*(N:ℝ)^2) (len : N ≤ M.sqrt)
    (h : (M+M.sqrt).primeCounting ≤ M.primeCounting + t)
    (ht : 8*(t:ℝ)*log N ≤ N) :
    (N:ℝ)/2 ≤ discrepancy M ((M:ℝ)+N) := by
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have m : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity) l
  have q : primePi ((M:ℝ)+N) - primePi M ≤ t := by
    unfold primePi
    rw [← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast, sub_le_iff_le_add, add_comm (t:ℝ)]
    have g := Nat.monotone_primeCounting (Nat.add_le_add_left len M)
    exact_mod_cast (g.trans h)
  have lm : 1 ≤ (M:ℝ)+N := by linarith
  have gl : log ((M:ℝ)+N) ≤ 4*log N := by
    have v := Real.log_le_log (by positivity : (0:ℝ) < (M:ℝ)+N) u
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at v
    push_cast at v
    linarith [Real.log_le_log (by norm_num) h2]
  have a := (theta_interval_primePi_comparison m
    (le_add_of_nonneg_right (Nat.cast_nonneg N : (0:ℝ) ≤ N))).2
  have b := mul_le_mul_of_nonneg_right q (Real.log_nonneg lm)
  have c := mul_le_mul_of_nonneg_left gl (Nat.cast_nonneg t)
  unfold discrepancy
  apply le_trans _ (neg_le_abs _)
  linarith only [a,b,c,ht]

/-- Each disjoint sparse interval consumes a distinct unit of the monotone
function supplied by the dyadic prime estimate. -/
private lemma count_charge {X t N : ℕ} {D : ℝ} {F : ℝ → ℝ}
    (hN : N = X.sqrt) (hn : 6 ≤ N)
    (mono : ∀ ⦃x y⦄, 0 < x → x ≤ y → F x ≤ F y)
    (total : F (4*(N:ℝ)^2) - F ((N:ℝ)^2) ≤ N * D)
    (each : ∀ M ∈ Icc X (2*X), (M+M.sqrt).primeCounting ≤ M.primeCounting + t →
      F M + N ≤ F ((M:ℝ)+N)) :
    packCap X t (⌊D⌋₊+1) := by
  intro S sub cap sep
  let code (a : ℕ) := ⌊(F a - F ((N:ℝ)^2))/N⌋₊
  have pos : 0 < (N:ℝ) := by positivity
  have step {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (h : a < b) : code a < code b := by
    obtain ⟨l,_,w⟩ := geometry hN hn (sub ha)
    have q : (a:ℝ) + N ≤ b := by
      have z := sep a ha b hb h
      exact_mod_cast (show a+N ≤ b by omega)
    have c := (each a (sub ha) (cap a ha)).trans (mono (by positivity) q)
    have ge := mono (by positivity) l
    have d : (code a : ℝ) ≤ (F a - F ((N:ℝ)^2))/N :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr ge) pos.le)
    rw [le_div_iff₀ pos] at d
    have z : ((code a + 1 : ℕ) : ℝ) ≤ (F b - F ((N:ℝ)^2))/N := by
      rw [le_div_iff₀ pos,Nat.cast_add_one]
      linarith
    exact Nat.le_floor z
  have bnd : S.card ≤ (range (⌊D⌋₊+1)).card := by
    refine card_le_card_of_injOn code ?_ ?_
    · intro a ha
      obtain ⟨l,u,_⟩ := geometry hN hn (sub ha)
      have v := mono (lt_of_lt_of_le (by positivity) l)
        (show (a:ℝ) ≤ 4*(N:ℝ)^2 by linarith)
      have d : (F a - F ((N:ℝ)^2))/N ≤ D := by
        rw [div_le_iff₀ pos]
        linarith
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono d))
    intro a ha b hb eq
    exact le_antisymm (le_of_not_gt fun h => (step hb ha h).ne eq.symm)
      (le_of_not_gt fun h => (step ha hb h).ne eq)
  simpa only [card_range] using bnd

def budget (X : ℕ) := ⌊(X.sqrt:ℝ)^((79:ℝ)/100)⌋₊+1

theorem analytic_cap :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℕ, 8*(t:ℝ)*log X.sqrt ≤ X.sqrt →
      packCap X t (budget X) := by
  have ns : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.mpr fun L => (eventually_ge_atTop (L^2)).mono fun _ h => Nat.le_sqrt'.mpr h
  let e : ℝ := 1/25000
  have he : 0 < e := by unfold e; norm_num
  have hu : e ≤ 1/2000 := by unfold e; norm_num
  have nt := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ns
  filter_upwards [nt.eventually (charge_total he hu 1), ns.eventually (by_length he hu 1),
    ns.eventually_ge_atTop 6,(tendsto_log_atTop.comp nt).eventually_gt_atTop 16]
    with X total u hn ht
  let N := X.sqrt
  change 6 ≤ N at hn
  change 16 < log N at ht
  have nr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have np := zero_lt_one.trans nr
  have f : floorLength N e ≤ (N:ℝ) :=
    div_le_self np.le (Real.one_le_rpow nr.le (by positivity))
  intro t small
  have eh : (79:ℝ)/100 = 3949/5000+5*e := by unfold e; norm_num
  unfold budget
  rw [eh]
  refine count_charge (F := chargeAt N e 1) rfl hn (fun _ _ h l => charge_mono nr h l e 1)
    total ?_
  intro M hm h
  obtain ⟨l,r,w⟩ := geometry (show N = X.sqrt by rfl) hn hm
  have d := large hn l r w h small
  have v := u M ((M:ℝ)+N) l (le_add_of_nonneg_right np.le) r
  rw [pow_one] at v
  have z := mul_le_mul_of_nonneg_left d (show 0 ≤ log N by linarith)
  linarith only [v,z,f,mul_lt_mul_of_pos_right ht (show 0 < (N:ℝ)/2 by positivity), np]

/-- Uniform in the number of missing odd integers. -/
theorem sparse_maxima :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℕ, 8*(t:ℝ)*log X.sqrt ≤ X.sqrt →
      (maxima X t).card ≤ ((2*X).sqrt+1) * budget X ∧
      (primeMaxima X t).card ≤ (t+1) * budget X := by
  have ns : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.mpr fun L => (eventually_ge_atTop (L^2)).mono fun _ h => Nat.le_sqrt'.mpr h
  have nt := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ns
  filter_upwards [analytic_cap,eventually_ge_atTop (16:ℕ),
    (tendsto_log_atTop.comp nt).eventually_ge_atTop 1] with X cap hx hl
  intro t ht
  change 1 ≤ log X.sqrt at hl
  have hs : 2*(t:ℝ) ≤ X.sqrt := by
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg t)]
  exact transfer hx (by exact_mod_cast hs) (cap t ht)

#print axioms analytic_cap
#print axioms sparse_maxima
end
end Toad

