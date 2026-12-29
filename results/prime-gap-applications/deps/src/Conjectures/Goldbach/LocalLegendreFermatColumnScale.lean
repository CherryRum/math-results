import Conjectures.Goldbach.LocalLegendreFermatColumnPacking
import Conjectures.Goldbach.LocalLegendreFermatLargeBlock

namespace LocalLegendre.FermatExtraColumns
open Finset DivisorReadout Real

private theorem poly_room {k : ℕ} (hk : 8≤k) : 6*k*(k+1)^3≤4^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 4 k]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
    nlinarith only [ih,Nat.zero_le (a^4),Nat.zero_le (a^3),Nat.zero_le (a^2),Nat.zero_le a]

theorem strip_explicit {k D H : ℕ} (hk : 8≤k) (mass : 8^k≤H) (dp : 0<D) :
    k*((Ioc D (D+H)).filter Nat.Prime).card≤5*H := by
  let Z : ℝ := 2^k
  have hz : 1<Z := one_lt_pow₀ (by norm_num) (by omega)
  have hp : 0<H := (pow_pos (by decide : 0<8) k).trans_le mass
  have cap := BrunTitchmarsh.primesBetween_le D H Z (by exact_mod_cast dp) (by exact_mod_cast hp) hz
  have inc : (((Ioc D (D+H)).filter Nat.Prime).card)≤BrunTitchmarsh.primesBetween D ((D:ℝ)+H) := by
    apply card_le_card
    intro p h
    obtain ⟨r,pr⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Ioc.mp r
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by simpa using lo.le,by simpa [←Nat.cast_add] using hi⟩,pr⟩
  have raw := (Nat.cast_le.mpr inc : ((((Ioc D (D+H)).filter Nat.Prime).card):ℝ)≤_).trans cap
  have lz : log Z=k*log 2 := log_pow ..
  have low : (k:ℝ)≤2*log Z := by
    rw [lz]
    nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤log 2 by linarith [log_two_gt_d9]) (Nat.cast_nonneg k)]
  have hi : log Z≤k := by
    rw [lz]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show log 2≤1 by linarith [log_two_lt_d9]) (Nat.cast_nonneg k)
  have lpos := log_pos hz
  have major : (k:ℝ)*(2*H/log Z)≤4*H := by
    rw [←mul_div_assoc,div_le_iff₀ lpos]
    nlinarith only [mul_le_mul_of_nonneg_left low (show (0:ℝ)≤2*H by positivity)]
  have poly : 6*(k:ℝ)*(k+1)^3≤(4:ℝ)^k := by exact_mod_cast poly_room hk
  have space : Z*(4:ℝ)^k≤H := by
    dsimp [Z]; rw [←mul_pow]; norm_num1
    exact_mod_cast mass
  have small := pow_le_pow_left₀ (show 0≤1+log Z by linarith) (show 1+log Z≤(k:ℝ)+1 by linarith) 3
  have error : (k:ℝ)*(6*Z*(1+log Z)^3)≤H := by
    nlinarith only [mul_le_mul_of_nonneg_left poly (show 0≤Z by positivity),
      mul_le_mul_of_nonneg_left small (show (0:ℝ)≤6*k*Z by positivity),space]
  exact_mod_cast (show (k:ℝ)*(((Ioc D (D+H)).filter Nat.Prime).card:ℝ)≤5*H by
    nlinarith only [mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg k),major,error])

/-- With a width n/k, R approximates the prime count to absolute error
10n/k² on every row from 16^k on. All constants and cutoffs are explicit. -/
theorem explicit_rough_error {k n : ℕ} (hk : 8≤k) (start : 16^k≤n) :
    let H := n/k
    let D := n-H
    let R := ((window n).filter (fun m => m.Coprime D.factorial)).card
    let P := ((window n).filter Nat.Prime).card
    P≤R ∧ k^2*(R-P)≤10*n := by
  let H := n/k
  let D := n-H
  have kp : 0<k := by omega
  have fit : H*k≤n := Nat.div_mul_le_self n k
  have mass : 8^k≤H := by
    apply (Nat.le_div_iff_mul_le kp).mpr
    have m := Nat.mul_le_mul_left (8^k) (Nat.lt_two_pow_self (n:=k)).le
    rw [←mul_pow] at m
    exact m.trans start
  have h8 : 8≤H := (Nat.le_self_pow (by omega : k≠0) 8).trans mass
  have small : 2*H≤n := by nlinarith only [fit,Nat.mul_le_mul_left H (show 2≤k by omega)]
  have cut : 8≤D := by dsimp [D]; omega
  have sum : D+H=n := Nat.sub_add_cancel (by omega)
  have near : n≤2*D := by omega
  have cube : n^2+2*n<(D+1)^3 := by
    nlinarith only [Nat.pow_le_pow_left near 2,Nat.mul_le_mul_right (D^2) cut,near,Nat.zero_le (D^2)]
  have cnt := column_identity (by omega : 2≤D) (by omega : D≤n) cube
  have band := strip_explicit hk mass (by omega : 0<D)
  rw [sum] at band
  have first : (firstPrimes n D).card≤((Ioc D n).filter Nat.Prime).card := by
    apply card_le_card
    intro p hp
    obtain ⟨r,pr,_⟩ := mem_first.mp hp
    exact mem_filter.mpr ⟨r,pr⟩
  have extra := extra_by_columns (n:=n) (by omega : 2≤D) (by omega)
  let P := ((window n).filter Nat.Prime).card
  let R := ((window n).filter (fun m => m.Coprime D.factorial)).card
  change R=P+_+_ at cnt
  change P≤R ∧ k^2*(R-P)≤10*n
  have count : R-P≤2*((Ioc D n).filter Nat.Prime).card := by omega
  have m := (Nat.mul_le_mul_left k count)
  have single : k*(R-P)≤10*H := by nlinarith only [m,band]
  exact ⟨by omega,by nlinarith only [Nat.mul_le_mul_left k single,fit]⟩

/-- Example of a sufficient count without primality testing in the row. -/
theorem explicit_test {k n : ℕ} (hk : 8≤k) (start : 16^k≤n)
    (surplus : 10*n<k^2*((window n).filter (fun m => m.Coprime (n-n/k).factorial)).card) :
    ∃ p∈window n, p.Prime := by
  have bound := (explicit_rough_error hk start).2
  have pos : 0<((window n).filter Nat.Prime).card := by
    by_contra! empty
    rw [show ((window n).filter Nat.Prime).card=0 by omega,Nat.sub_zero] at bound
    exact surplus.not_ge bound
  obtain ⟨p,hp⟩ := card_pos.mp pos
  exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

set_option exponentiation.threshold 4096 in
/-- The rough-count sufficient test is attained on a definite fraction
of the prescribed giant block, with the wide cutoff n - floor(n/1024). -/
theorem explicit_block_passes :
    let N : ℕ := 2^4096
    ∃ S ⊆ range N, N≤196*S.card ∧ ∀ j∈S,
      let n := N+j
      10*n<1024^2*((window n).filter (fun m => m.Coprime (n-n/1024).factorial)).card := by
  let N : ℕ := 2^4096
  obtain ⟨S,inside,many,rich⟩ := FermatAdaptive.explicit_block
  refine ⟨S,inside,many,?_⟩
  intro j member
  let n := N+j
  have start : 16^1024≤n := by
    calc (16:ℕ)^1024 = (2^4)^1024 := by rw [show (2:ℕ)^4=16 by decide]
         _ = 2^4096 := (pow_mul (2:ℕ) 4 1024).symm
         _ ≤ n := Nat.le_add_right ..
  have pr := (explicit_rough_error (by decide : 8≤1024) start).1
  obtain ⟨inc,_,size⟩ := rich j member
  have total := size.trans (Nat.mul_le_mul_left 32768 (card_le_card inc))
  have same : LocalGoldbach.SquareRichIntervals.primes n=(window n).filter Nat.Prime := by
    ext p
    rw [LocalGoldbach.SquareRichIntervals.mem_primes,mem_filter,window,mem_Ioc]
    constructor
    · rintro ⟨h,a,b⟩; exact ⟨⟨a,by nlinarith only [b]⟩,h⟩
    · rintro ⟨⟨a,b⟩,h⟩; exact ⟨h,a,by nlinarith only [b]⟩
  change N≤32768*(LocalGoldbach.SquareRichIntervals.primes n).card at total
  rw [same] at total
  have cap := total.trans (Nat.mul_le_mul_left _ pr)
  have lower := mem_range.mp (inside member)
  change j<N at lower
  change 10*(N+j)<1048576*((window n).filter (fun m => m.Coprime (n-n/1024).factorial)).card
  omega

#print axioms explicit_block_passes
#print axioms explicit_rough_error
#print axioms explicit_test
end LocalLegendre.FermatExtraColumns
