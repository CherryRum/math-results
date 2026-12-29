import Conjectures.Goldbach.LocalLegendreDilationSquareSaving

/-! Only products of distinct primes remain in a sufficient one-sided test.
The excluded primes may be chosen separately at each sampled width. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail

def admissible (N W : ℕ) : Prop :=
  0 < W ∧ (∀p : ℕ, p.Prime → p∣W → p≤N^2) ∧
  (W≤N ∨ (W.divisors.card:ℝ)≤(N:ℝ)^(1/8:ℝ))

def sampleWidth (N m : ℕ) := gridWidth (N^2) m (bins N) 1
def distinctTransform (N : ℕ) (w : ℕ → ℕ) : ℝ :=
  ∑m∈Ico (2*N) (terminal N),
    slope m*distinctCompositeSine (N^2) (sampleWidth N m) (w (sampleWidth N m))

theorem terminal_square : ∀ᶠ N : ℕ in atTop, terminal N≤N^2 := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<4/5)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [endpoint_profile,grow.eventually_ge_atTop 512,eventually_ge_atTop (1:ℕ)] with N prof large hn
  have np : 0<(N:ℝ) := by exact_mod_cast hn
  change 512 ≤ (N:ℝ)^(4/5:ℝ) at large
  have idn : (N:ℝ)^(1/5:ℝ)*(N:ℝ)^(4/5:ℝ)=N := by rw [←rpow_add np]; norm_num
  have prod := mul_le_mul_of_nonneg_left large (rpow_nonneg np.le (1/5))
  rw [idn] at prod
  exact_mod_cast prof.2.1.trans (show 512*(N:ℝ)^(1/5:ℝ)*N≤(N:ℝ)^2 by
    nlinarith only [mul_le_mul_of_nonneg_right prod np.le])

theorem distinct_grid_error : ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℕ,
    (∀k : ℕ, N≤k → k<terminal N → admissible N (w k)) →
    |gridTransform N 1-distinctTransform N w| ≤ 1/(64*log N) := by
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [squarefree_negligible (by norm_num : (0:ℝ)<1/512),sparse_negligible (by norm_num : (0:ℝ)<1/512),
    terminal_square,endpoint_profile,fixed_modulus_fits (by decide : 0<1),
    (tendsto_log_atTop.comp nt).eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N sm sparse sqr prof room lg hn w allowed
  change 1≤log (N:ℝ) at lg
  have lp : 0<log (N:ℝ) := by linarith only [lg]
  have bl := Nat.le_ceil (4096*log (N:ℝ))
  change 4096*log (N:ℝ) ≤ bins N at bl
  have b2 : 2≤bins N := by exact_mod_cast (show (2:ℝ)≤bins N by linarith only [bl,lg])
  let g (m : ℕ) := |gridSignal N 1 m-distinctCompositeSine (N^2) (sampleWidth N m) (w (sampleWidth N m))|
  have cap (m : ℕ) (hm : m∈Ico (2*N) (terminal N)) : g m≤1/(512*(log N)^2)*m := by
    obtain ⟨mn,mh⟩ := mem_Ico.mp hm
    let k := sampleWidth N m
    let Q := gridStep m (bins N) 1
    obtain ⟨_,fit,near,low,_⟩ := grid_spec (a:=N^2) b2 (by decide : 0<1) (room.trans mn)
    change k ≤ m at fit
    change m-k<Q at near
    change bins N*Q ≤ m at low
    have q2 := (Nat.mul_le_mul_right Q b2).trans low
    have nk : N≤k := by omega
    obtain ⟨wp,avoid,wa⟩ := allowed k nk (fit.trans_lt mh)
    have comp := distinct_difference_of (a:=N^2) (k:=k) (W:=w k) (by
      intro i _ pr
      exact pr.coprime_iff_not_dvd.mpr (fun dv => by have := avoid _ pr dv; omega))
    have eqn : gridSignal N 1 m=sine (N^2) k := (prime_eq_composite (by decide : 0<1)
      (Nat.one_le_pow _ _ (by omega : 1≤N)) (by omega : 0 < k) (one_dvd _)).symm
    have bound : |squarefreeSine (N^2) k (w k)|≤(1/512)*(k:ℝ)/(log N)^2 := by
      rcases wa with size|budget
      · exact sm wp size nk (fit.trans (mh.le.trans sqr))
      · exact sparse wp budget nk (fit.trans (mh.le.trans sqr))
    change |gridSignal N 1 m-distinctCompositeSine (N^2) k (w k)|≤_
    rw [eqn,abs_sub_comm,comp]
    apply bound.trans
    calc (1/512:ℝ)*k/(log N)^2 = 1/(512*(log N)^2)*k := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr fit) (by positivity)
  have total := weighted_cap g (by omega : 0 < 2*N) prof.1 (by positivity) cap
  have wid := mul_le_mul_of_nonneg_left prof.2.2.1 (show 0≤2*Real.pi*(1/(512*(log (N:ℝ))^2)) by positivity)
  have cutoff : 2*Real.pi*(1/(512*(log (N:ℝ))^2))*log N ≤ 1/(64*log N) := by field_simp; linarith only [pi_lt_four]
  apply le_trans _ (total.trans (wid.trans cutoff))
  rw [gridTransform,distinctTransform,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  apply sum_congr rfl; intro m _
  rw [←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ slope m by unfold slope; positivity)]

theorem distinct_density : ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℕ,
    (∀k : ℕ, N≤k → k<terminal N → admissible N (w k)) →
    3/(32*log N) ≤ Real.pi/N*rowPrimes N+distinctTransform N w := by
  filter_upwards [grid_density,distinct_grid_error,fixed_modulus_fits (by decide : 0<1)] with N den approx room w allowed
  have lower := den 1 (by decide) room
  have error := (abs_le.mp (approx w allowed)).2
  linarith only [lower,error,show 7/(64*log (N:ℝ))-1/(64*log N)=3/(32*log N) by ring]

theorem distinct_implies_many : ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℕ,
    (∀k : ℕ, N≤k → k<terminal N → admissible N (w k)) →
    distinctTransform N w ≤ 1/(16*log N) → (N:ℝ)/(32*Real.pi*log N) ≤ rowPrimes N := by
  filter_upwards [distinct_density,eventually_ge_atTop (2:ℕ)] with N den hn w allowed cap
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have v : 1/(32*log (N:ℝ))≤Real.pi/N*rowPrimes N := by
    linarith only [den w allowed,cap,show 3/(32*log (N:ℝ))-1/(16*log N)=1/(32*log N) by ring]
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp at v; linarith only [v]

#print axioms distinct_grid_error
#print axioms distinct_density
#print axioms distinct_implies_many
/-- The terms removed from the composite sum, exactly. Each contains
the square of a prime. -/
def repeatedSine (a k W : ℕ) : ℝ :=
  ∑i∈range k,if (a+i+1).Coprime W ∧ ¬Squarefree (a+i+1) then sin (theta (i+1) k) else 0

theorem decompose_composites (a k W : ℕ) :
    compositeSine a k W=distinctCompositeSine a k W+repeatedSine a k W := by
  rw [compositeSine,distinctCompositeSine,repeatedSine,←sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [show a+(i+1)=a+i+1 by omega]
  by_cases pr : (a+i+1).Prime
  · simp [pr,pr.squarefree]
  · by_cases cop : (a+i+1).Coprime W <;> by_cases sf : Squarefree (a+i+1) <;> simp [pr,cop,sf]

theorem repeated_negligible {η : ℝ} (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ {k W : ℕ}, 0 < W → W≤N → N≤k → k≤N^2 → W ∣ 2*N^2+k →
      |repeatedSine (N^2) k W| ≤ η*k/(log N)^2 := by
  filter_upwards [squarefree_negligible ep] with N small k W wp wn nk kk align
  have kp : 0 < k := (wp.trans_le wn).trans_le nk
  have wa := wn.trans (Nat.le_self_pow (by decide : 2≠0) N)
  have split := decompose_composites (N^2) k W
  have eqn := distinct_difference wp wa k
  rw [prime_eq_composite wp wa kp align] at eqn
  rw [show repeatedSine (N^2) k W= -squarefreeSine (N^2) k W by linarith only [split,eqn],abs_neg]
  exact small wp wn nk kk

#print axioms repeated_negligible

end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail
