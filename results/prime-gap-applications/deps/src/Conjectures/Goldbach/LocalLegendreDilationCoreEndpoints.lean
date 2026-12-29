import Conjectures.Goldbach.LocalLegendreDilationEndpointMask

/-! The signed criterion can be tested with only two nonnegative cosine
masses. No rounding or numerical quadrature enters the criterion. -/
noncomputable section
open Finset Filter Real
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail

def keepCore (N r : ℕ) : Prop := avoids (sievingPrimes (roughCut N)) (N^2+r) ∧
  ¬(N^2+r).Prime ∧ Squarefree (N^2+r) ∧ (N^2+r).primeFactors.card<factorCut N

def endpointGap (N : ℕ) (keep : ℕ → Prop) :=
  maskedMass keep (2*N)-maskedMass keep (terminal N)

private theorem core_wave (N k : ℕ) : maskedSine (keepCore N) k=coreSine N k := by
  unfold maskedSine coreSine
  apply sum_congr rfl; intro i _
  unfold keepCore coreEntry
  rw [←Nat.add_assoc]
  split <;> rename_i h <;> simp [h]

private theorem raw_error {N k : ℕ} (hn : 2^40960≤N) (lg : 4≤log (N:ℝ)) (nk : N≤k) (kk : k≤N^2) :
    |sine (N^2) k-coreSine N k| ≤ 3*k/(1024*(log N)^2) := by
  let P := sievingPrimes (roughCut N)
  have np := lt_of_lt_of_le (by positivity : 0<2^40960) hn
  have cut : roughCut N≤N^2 := by
    apply le_trans _ (Nat.le_self_pow (by decide : 2≠0) N)
    apply le_trans _ (Nat.pow_log_le_self 2 np.ne')
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have pr (p : ℕ) (hp : p∈P) : p.Prime := (mem_filter.mp hp).2
  have lim (p : ℕ) (hp : p∈P) : p≤roughCut N := (mem_Icc.mp (mem_filter.mp hp).1).2
  have small := rough_window ((Nat.pow_le_pow_right (by decide : 0<2) (by decide : 4000≤40960)).trans hn)
    nk (N^2) pr lim
  have eqn := rough_transfer (a:=N^2) (k:=k) pr (fun p hp => (lim p hp).trans cut)
  have tri := abs_sub_le (sine (N^2) k) (roughComposite (N^2) k P) (coreSine N k)
  rw [abs_sub_comm (sine (N^2) k) (roughComposite (N^2) k P),eqn] at tri
  have c := core_window hn lg nk kk
  change |roughComposite (N^2) k P-coreSine N k|≤_ at c
  linarith only [tri,small,c,show 3*(k:ℝ)/(1024*(log N)^2)=k/(1024*(log N)^2)+2*k/(1024*(log N)^2) by ring]

theorem endpoint_density : ∀ᶠ N : ℕ in atTop,
    13/(128*log N) ≤ Real.pi/N*rowPrimes N + endpointGap N (keepCore N) := by
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [aggregate_lower,endpoint_profile,terminal_square,(tendsto_log_atTop.comp cast).eventually_ge_atTop 4,
    eventually_ge_atTop (2^40960:ℕ)] with N den prof sqr lg hn
  have np := lt_of_lt_of_le (by positivity : 0<2^40960) hn
  change 4≤log (N:ℝ) at lg
  have lp : 0<log (N:ℝ) := by linarith only [lg]
  let g (m : ℕ) := |sine (N^2) m-coreSine N m|
  have cap (m : ℕ) (hm : m∈Ico (2*N) (terminal N)) : g m≤3/(1024*(log N)^2)*m := by
    obtain ⟨low,hi⟩ := mem_Ico.mp hm
    exact (raw_error hn lg (by omega : N ≤ m) (hi.le.trans sqr)).trans_eq (by ring)
  have total := weighted_cap g (by omega : 0<2*N) prof.1 (by positivity) cap
  have wid := mul_le_mul_of_nonneg_left prof.2.2.1 (show 0≤2*Real.pi*(3/(1024*(log (N:ℝ))^2)) by positivity)
  have bound : 2*Real.pi*(3/(1024*(log (N:ℝ))^2))*log N≤3/(128*log N) := by field_simp; linarith only [pi_lt_four]
  have er : |transform (N^2) (2*N) (terminal N)+maskedTransform (keepCore N) (2*N) (terminal N)| ≤ 3/(128*log N) := by
    apply le_trans _ (total.trans (wid.trans bound))
    rw [transform,maskedTransform,←sum_add_distrib]
    apply (abs_sum_le_sum_abs _ _).trans_eq
    apply sum_congr rfl; intro m _
    rw [core_wave,←mul_add,←sub_eq_add_neg,abs_mul,abs_of_nonneg (show 0 ≤ slope m by unfold slope; positivity)]
  have t := (abs_le.mp (masked_telescope (by omega : 0<2*N) prof.1 (keepCore N))).2
  have ep := prof.2.2.2.2
  have rem : (2*Real.pi)^2*(1/((2*N:ℕ):ℝ)-1/terminal N)≤1/(64*log N) := by
    push_cast
    apply le_trans _ ep
    have non := mul_nonneg (sq_nonneg (2*Real.pi)) (show 0≤1/(terminal N:ℝ) by positivity)
    linarith only [non,show (2*Real.pi)^2/(2*(N:ℝ))=(2*Real.pi)^2*(1/(2*N)) by ring]
  unfold endpointGap
  linarith only [den,(abs_le.mp er).2,t,rem,
    show 9/(64*log (N:ℝ))-3/(128*log N)-1/(64*log N)=13/(128*log N) by ring]

theorem endpoint_implies_many : ∀ᶠ N : ℕ in atTop,
    endpointGap N (keepCore N)≤1/(16*log N) → 5*(N:ℝ)/(128*Real.pi*log N)≤rowPrimes N := by
  filter_upwards [endpoint_density,eventually_ge_atTop (2:ℕ)] with N den hn cap
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have v : 5/(128*log (N:ℝ))≤Real.pi/N*rowPrimes N := by
    linarith only [den,cap,show 13/(128*log (N:ℝ))-1/(16*log N)=5/(128*log N) by ring]
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp at v; linarith only [v]

#print axioms endpoint_density
#print axioms endpoint_implies_many
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail
