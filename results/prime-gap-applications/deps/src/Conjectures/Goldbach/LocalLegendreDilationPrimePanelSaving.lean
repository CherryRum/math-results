import Conjectures.Goldbach.LocalLegendreDilationPrimePanel
import Conjectures.Goldbach.DyadicCellShortPrimeFloor

/-! Uniform logarithmic saving for every sufficiently large square row and
every balanced dyadic factor band. Both coordinates are required to be prime. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail.Panel

def allPrimePairs (N W : ℕ) := (physical N W).filter fun x => x.1.Prime ∧ x.2.Prime

private theorem cutoff {N : ℕ} (large : 2^24≤N) :
    ∃ z : ℕ,2≤z ∧ z^24≤N ∧ N≤z^48 := by
  let b := Nat.log 2 N/24
  have hb := Nat.le_log_of_pow_le (by decide : 1<2) large
  have bp : 1≤b := by dsimp [b]; omega
  have low : b*24≤Nat.log 2 N := Nat.div_mul_le_self _ _
  have high : Nat.log 2 N+1≤b*48 := by dsimp [b]; omega
  have np : N≠0 := by omega
  refine ⟨2^b, (by simpa using Nat.pow_le_pow_right (by decide : 0<2) bp),?_,?_⟩
  · rw [←pow_mul]; exact (Nat.pow_le_pow_right (by decide) low).trans (Nat.pow_log_le_self 2 np)
  · rw [←pow_mul]; exact (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le.trans
      (Nat.pow_le_pow_right (by decide) high)

private theorem full_count {N W z : ℕ} (z2 : 2≤z) (zw : z^2≤W) (wn : W≤N) :
    allPrimePairs N W=primePairs (physical N W) z := by
  ext x
  simp only [allPrimePairs,primePairs,mem_filter]
  constructor
  · rintro ⟨hp,pp,qp⟩
    have h := mem_physical.mp hp
    have zsq : 2*z≤z^2 := by simpa [pow_two] using Nat.mul_le_mul_right z z2
    refine ⟨hp,by omega,pp,?_,qp⟩
    by_contra! small
    have no := Nat.mul_le_mul h.2.1 small
    have high := Nat.mul_le_mul wn (zsq.trans (zw.trans wn))
    have eq : 2*W*z=W*(2*z) := by ring
    rw [eq] at no
    have := no.trans high
    rw [pow_two] at h
    omega
  · tauto

theorem explicit_prime_panel {z N W : ℕ} (z2 : 2≤z) (zlow : z^24≤N) (nw : N≤W^2) (wn : W≤N) :
    ((allPrimePairs N W).card:ℝ)≤2*N*log 2/(log z)^2+3000*((N:ℝ)^(1/6:ℝ))^5 := by
  have zp : 0<z := by omega
  have nr : 1≤(N:ℝ) := by exact_mod_cast ((Nat.pow_pos zp (n:=24)).trans_le zlow)
  have zw : z^2≤W := by
    have cmp := (Nat.pow_le_pow_right zp (by decide : 2*2≤24)).trans (zlow.trans nw)
    rw [pow_mul] at cmp
    exact le_of_pow_le_pow_left₀ (by decide : 2≠0) (Nat.zero_le _) cmp
  have zn := (Nat.pow_le_pow_right zp (by decide : 10≤24)).trans zlow
  rw [full_count z2 zw wn]
  have raw := prime_panel z2 zw zn wn
  let T : ℝ := (N:ℝ)^(1/6:ℝ)
  have T1 : 1≤T := one_le_rpow nr (by norm_num)
  have T6 : T^6=(N:ℝ) := by dsimp [T]; rw [←rpow_mul_natCast (by positivity)]; norm_num
  have z4 : (z:ℝ)^4≤T := by
    apply le_of_pow_le_pow_left₀ (by decide : 6≠0) (by linarith only [T1])
    rw [T6,←pow_mul]; exact_mod_cast zlow
  have cube : ((N:ℝ)^2+2*N)^(1/3:ℝ)≤2*T^4 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (by positivity)
    rw [←rpow_mul_natCast (by positivity)]; norm_num
    rw [←T6]
    nlinarith only [pow_le_pow_right₀ T1 (by decide : 6≤12)]
  have wr : 0<(W:ℝ) := by exact_mod_cast (zp.trans_le ((Nat.le_self_pow (by decide : 2≠0) z).trans zw))
  have divW : (N:ℝ)/W≤T^4 := by
    apply (div_le_iff₀ wr).mpr
    have cmp : T^3≤(W:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : 2≠0) wr.le
      rw [←pow_mul]; exact T6.le.trans (by exact_mod_cast nw)
    rw [←T6]
    have powcmp := pow_le_pow_right₀ T1 (by decide : 3≤4)
    nlinarith only [mul_le_mul powcmp cmp (by positivity : 0≤T^3) (by positivity : 0≤T^4)]
  have err : 1400*((N:ℝ)^2+2*N)^(1/3:ℝ)+8*N/W+1≤3000*T^4 := by
    nlinarith only [cube,divW,one_le_pow₀ T1 (n:=4), show 8*(N:ℝ)/W=8*(N/W) by ring]
  have err' := mul_le_mul z4 err (by positivity) (by positivity : 0≤T)
  apply raw.trans (add_le_add le_rfl _)
  exact err'.trans_eq (by change T*(3000*T^4)=3000*T^5; ring)

theorem all_prime_panel_saving : ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, N≤W^2 → W≤N →
    ((allPrimePairs N W).card:ℝ)≤5000*N/(log N)^2 := by
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (2^24:ℕ),cast.eventually
    (GoldbachOC103.eventually_power_log_bound 0 (1/6) 3000 1 2 (by norm_num) (by norm_num))]
    with N nlarge growth W nw wn
  obtain ⟨z,z2,zlow,zhigh⟩ := cutoff nlarge
  let T : ℝ := (N:ℝ)^(1/6:ℝ)
  have nr : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have T1 : 1≤T := one_le_rpow nr (by norm_num)
  have T6 : T^6=(N:ℝ) := by dsimp [T]; rw [←rpow_mul_natCast (by positivity)]; norm_num
  have npos : 0<(N:ℝ) := by linarith only [nr]
  have raw := explicit_prime_panel z2 zlow nw wn
  have gr := growth.2
  simp only [rpow_zero,mul_one,one_mul] at gr
  change 3000*(log (N:ℝ))^2≤T at gr
  have rem : 3000*T^5≤N/(log N)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (log_pos (by exact_mod_cast (show 1<N by omega))))).mpr
    calc _ = T^5*(3000*(log (N:ℝ))^2) := by ring
         _ ≤ T^5*T := mul_le_mul_of_nonneg_left gr (by positivity)
         _ = T^6 := by ring
         _ = _ := T6
  have lz := log_pos (show 1<(z:ℝ) by exact_mod_cast z2)
  have ln := log_pos (show 1<(N:ℝ) by exact_mod_cast (show 1<N by omega))
  have xl := log_le_log npos (by exact_mod_cast zhigh : (N:ℝ)≤(z:ℝ)^48)
  rw [log_pow] at xl
  have lp : (log (N:ℝ))^2≤2304*(log (z:ℝ))^2 := by
    have sq := pow_le_pow_left₀ ln.le xl 2
    norm_num [mul_pow] at sq
    exact sq
  have main : 2*(N:ℝ)*log 2/(log z)^2≤4608*N/(log N)^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos lz) (sq_pos_of_pos ln)).mpr
    have a := mul_le_mul_of_nonneg_left lp (show 0≤2*(N:ℝ) by positivity)
    have b := mul_le_mul_of_nonneg_right (show log (2:ℝ)≤1 by linarith only [log_two_lt_d9])
      (show 0≤2*(N:ℝ)*(log N)^2 by positivity)
    linarith only [a,b]
  apply raw.trans ((add_le_add main rem).trans _)
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [npos]

#print axioms all_prime_panel_saving
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail.Panel
