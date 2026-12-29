import Conjectures.Goldbach.LocalLegendreFermatPairs
import Conjectures.Goldbach.LocalLegendreScaledCap

namespace LocalLegendre.FermatPairs
open Finset Filter Real DivisorReadout

/-- A single prescribed choice H=floor(sqrt n) works from row 16 onward. -/
theorem sqrt_identity {n : ℕ} (large : 16≤n) :
    (roughRow n n.sqrt).card=((window n).filter Nat.Prime).card+(offsets n n.sqrt).card := by
  let H := n.sqrt
  have h4 : 4≤H := Nat.le_sqrt.mpr large
  have hsq : H^2≤n := Nat.sqrt_le' n
  have times := Nat.mul_le_mul_right H h4
  have cut : 4≤n-H := by nlinarith only [times,hsq,h4,Nat.sub_add_cancel (show H≤n by nlinarith only [times,hsq])]
  have restore := Nat.sub_add_cancel (show H≤n by nlinarith only [hsq,times])
  apply count_identity (by omega) (by exact le_trans (by decide : 2≤4) cut)
  · nlinarith only [hsq,times]
  · change n+1+H<(n-H+1)^2
    nlinarith only [restore,Nat.mul_le_mul_right (n-H) cut,hsq,times,cut]

theorem offsets_le_between (n H : ℕ) : (offsets n H).card≤
    BrunTitchmarsh.primesBetween ((n+1:ℕ):ℝ) (((n+1:ℕ):ℝ)+H) := by
  apply card_le_card_of_injOn (fun t => n+1+t)
  · intro t ht
    obtain ⟨rng,_,_,pp⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,pp⟩
    · simp
    · change n+1+t ≤ ⌊((n+1:ℕ):ℝ)+(H:ℝ)⌋₊
      rw [←Nat.cast_add,Nat.floor_natCast]
      exact Nat.add_le_add_left (mem_Icc.mp rng).2 _
  · intro a _ b _ eq; exact Nat.add_left_cancel eq

theorem offsets_upper (n H : ℕ) (h : 0<H) (Z : ℝ) (hz : 1<Z) :
    ((offsets n H).card:ℝ) ≤ 2*H/log Z+6*Z*(1+log Z)^3 := by
  let x : ℝ := ((n+1:ℕ):ℝ)
  have incl := offsets_le_between n H
  exact (Nat.cast_le.mpr incl).trans (BrunTitchmarsh.primesBetween_le x H Z
    (by dsimp [x]; positivity) (by exact_mod_cast h) hz)

theorem interval_cap : ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, 0<x →
    (BrunTitchmarsh.primesBetween x (x+H):ℝ)*log H≤5*H := by
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [cast.eventually (GoldbachOC103.eventually_power_log_bound (1/2) 1 48 1 4
    (by norm_num) (by norm_num)),(tendsto_log_atTop.comp cast).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with H u l h2
  intro x xpos
  change 1≤log (H:ℝ) at l
  have hr : 1<(H:ℝ) := by exact_mod_cast (show 1<H by omega)
  let Z := (H:ℝ)^(1/2:ℝ)
  have hz : 1<Z := one_lt_rpow hr (by norm_num)
  have zlog : log Z=log H/2 := by dsimp [Z]; rw [log_rpow (by positivity)]; ring
  have pos : 0≤log (H:ℝ) := by linarith
  have upper := mul_le_mul_of_nonneg_right (BrunTitchmarsh.primesBetween_le x H Z xpos (by positivity) hz) pos
  rw [zlog,add_mul] at upper
  have cancel : (2*(H:ℝ)/(log H/2))*log H=4*H := by field_simp [show log (H:ℝ)≠0 by linarith]; ring
  rw [cancel] at upper
  have power := pow_le_pow_left₀ (by linarith : 0≤1+log (H:ℝ)/2)
    (show 1+log (H:ℝ)/2 ≤ 2*log H by linarith) 3
  have term := mul_le_mul_of_nonneg_left power (show 0≤6*Z*log H by positivity)
  have bound := u.2
  rw [rpow_one,one_mul] at bound
  change 48*Z*log H^4≤(H:ℝ) at bound
  nlinarith only [upper,term,bound]

/-- The correction is O(H/log H), uniformly in the location of the row. -/
theorem uniform_cap : ∀ᶠ H : ℕ in atTop, ∀ n : ℕ,
    ((offsets n H).card:ℝ)*log H≤5*H := by
  filter_upwards [interval_cap,eventually_ge_atTop (1:ℕ)] with H cap h
  intro n
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (offsets_le_between n H))
    (log_nonneg (by exact_mod_cast h))).trans (cap _ (by positivity))

/-- One-sided target for every sufficiently large individual row. -/
theorem sufficient : ∀ᶠ n : ℕ in atTop,
    5*(n.sqrt:ℝ)<((roughRow n n.sqrt).card:ℝ)*log n.sqrt →
    ∃ p∈window n, Nat.Prime p := by
  have lim : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (k*k)] with n hn
    exact Nat.le_sqrt.mpr hn
  filter_upwards [lim.eventually uniform_cap,eventually_ge_atTop (16:ℕ)] with n upper hn
  intro excess
  have cnt := sqrt_identity hn
  by_contra! no
  have empty : (window n).filter Nat.Prime=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp; exact no p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  rw [empty,card_empty,zero_add] at cnt
  rw [cnt] at excess
  exact (upper n).not_gt excess

#print axioms sqrt_identity
#print axioms offsets_upper
#print axioms uniform_cap
#print axioms sufficient
end LocalLegendre.FermatPairs
