import Conjectures.Goldbach.LocalLegendreDilationRoughScale

/-! Transfer the square-interval prime criterion to rough composites.
The collection of discarded primes may differ at each sampled width. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail

def roughTransform (N : ℕ) (P : ℕ → Finset ℕ) : ℝ :=
  ∑m∈Ico (2*N) (terminal N),
    slope m*roughComposite (N^2) (sampleWidth N m) (P (sampleWidth N m))

theorem rough_grid_error : ∀ᶠ N : ℕ in atTop, ∀ P : ℕ → Finset ℕ,
    (∀k p, p∈P k → p.Prime ∧ p≤2^(roughExponent N)) →
    |gridTransform N 1-roughTransform N P| ≤ 1/(128*log N) := by
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [endpoint_profile,fixed_modulus_fits (by decide : 0<1),
    (tendsto_log_atTop.comp nt).eventually_ge_atTop 1,eventually_ge_atTop (2^4000:ℕ)]
    with N prof room lg hn P allowed
  change 1≤log (N:ℝ) at lg
  have np : 0<N := lt_of_lt_of_le (by positivity : 0<2^4000) hn
  have lp : 0<log (N:ℝ) := by linarith only [lg]
  have bl := Nat.le_ceil (4096*log (N:ℝ))
  change 4096*log (N:ℝ) ≤ bins N at bl
  have b2 : 2≤bins N := by exact_mod_cast (show (2:ℝ)≤bins N by linarith only [bl,lg])
  have small : 2^(roughExponent N) ≤ N^2 := by
    apply le_trans _ (Nat.le_self_pow (by decide : 2≠0) N)
    apply le_trans _ (Nat.pow_log_le_self 2 np.ne')
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  let g (m : ℕ) := |gridSignal N 1 m-roughComposite (N^2) (sampleWidth N m) (P (sampleWidth N m))|
  have cap (m : ℕ) (hm : m∈Ico (2*N) (terminal N)) : g m≤1/(1024*(log N)^2)*m := by
    obtain ⟨mn,_⟩ := mem_Ico.mp hm
    let k := sampleWidth N m
    let Q := gridStep m (bins N) 1
    obtain ⟨_,fit,near,low,_⟩ := grid_spec (a:=N^2) b2 (by decide : 0<1) (room.trans mn)
    change k ≤ m at fit
    change m-k<Q at near
    change bins N*Q ≤ m at low
    have q2 := (Nat.mul_le_mul_right Q b2).trans low
    have nk : N≤k := by omega
    have eqn : gridSignal N 1 m=sine (N^2) k := (prime_eq_composite (by decide : 0<1)
      (Nat.one_le_pow _ _ np) (by omega : 0 < k) (one_dvd _)).symm
    change |gridSignal N 1 m-roughComposite (N^2) k (P k)|≤_
    rw [eqn,abs_sub_comm,rough_transfer (fun p h => (allowed k p h).1) (fun p h => (allowed k p h).2.trans small)]
    exact (rough_window hn nk _ (fun p h => (allowed k p h).1) (fun p h => (allowed k p h).2)).trans
      ((div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr fit) (by positivity)).trans_eq (by ring))
  have total := weighted_cap g (by omega : 0 < 2*N) prof.1 (by positivity) cap
  have wid := mul_le_mul_of_nonneg_left prof.2.2.1 (show 0≤2*Real.pi*(1/(1024*(log (N:ℝ))^2)) by positivity)
  have cutoff : 2*Real.pi*(1/(1024*(log (N:ℝ))^2))*log N≤1/(128*log N) := by field_simp; linarith only [pi_lt_four]
  apply le_trans _ (total.trans (wid.trans cutoff))
  rw [gridTransform,roughTransform,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  apply sum_congr rfl; intro m _
  rw [←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ slope m by unfold slope; positivity)]

theorem rough_implies_many : ∀ᶠ N : ℕ in atTop, ∀ P : ℕ → Finset ℕ,
    (∀k p, p∈P k → p.Prime ∧ p≤2^(roughExponent N)) →
    roughTransform N P ≤ 1/(16*log N) → 5*(N:ℝ)/(128*Real.pi*log N) ≤ rowPrimes N := by
  filter_upwards [grid_density,rough_grid_error,fixed_modulus_fits (by decide : 0<1),
    eventually_ge_atTop (2:ℕ)] with N den err room hn P allowed cap
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have v : 5/(128*log (N:ℝ))≤Real.pi/N*rowPrimes N := by
    linarith only [den 1 (by decide) room,(abs_le.mp (err P allowed)).2,cap,
      show 7/(64*log (N:ℝ))-1/(128*log N)-1/(16*log N)=5/(128*log N) by ring]
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp at v; linarith only [v]

theorem sample_exponent : roughExponent (2^4000)=20 := by
  rw [roughExponent,Nat.log_pow (by decide)]
  change Nat.sqrt (20^2)=20
  exact Nat.sqrt_eq _

#print axioms rough_grid_error
#print axioms rough_implies_many
#print axioms sample_exponent
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail
