import Conjectures.Goldbach.LocalLegendreFermatColumnDecoder

namespace LocalLegendre.FermatExtraColumns
open Finset Filter DivisorReadout

/-- The first cofactor has a linear part plus a discrete curvature term.
For a fixed quotient the two candidate primes have constant sum. -/
theorem first_by_gap {p n : ℕ} (positive : 0<p) (pn : p≤n) (odd : p%2=1) :
    firstOdd n p=2*n-p+2*(((n-p)^2)/(2*p)+1) := by
  let a := n-p
  let z := a^2/(2*p)
  let q := p+2*a+2*(z+1)
  have pa : p+a=n := Nat.add_sub_of_le pn
  have max := Nat.div_mul_le_self (a^2) (2*p)
  have next := Nat.lt_mul_div_succ (a^2) (by omega : 0<2*p)
  change z*(2*p)≤a^2 at max
  change a^2<2*p*(z+1) at next
  have lo : n^2<p*q := by dsimp [q]; rw [←pa]; nlinarith only [next]
  have hi : p*(q-2)≤n^2 := by
    dsimp [q]; rw [←pa]
    have sub : p+2*a+2*(z+1)-2=p+2*a+2*z := by omega
    rw [sub]; nlinarith only [max]
  have l : n^2/p<q := (Nat.div_lt_iff_lt_mul positive).mpr (by simpa [mul_comm] using lo)
  have u : q-2≤n^2/p := (Nat.le_div_iff_mul_le positive).mpr (by simpa [mul_comm] using hi)
  have o : q%2=1 := by dsimp [q]; omega
  change firstOdd n p=2*n-p+2*(z+1)
  have first : firstOdd n p=q := by unfold firstOdd; omega
  rw [first]; dsimp [q]; omega

/-- Above half the row index an odd factor contributes at most one
non-first product, even if several centers are geometrically available. -/
theorem extra_by_columns {n D : ℕ} (d2 : 2≤D) (half : n≤2*(D+1)) :
    (extraCenters n D).card≤((Ioc D n).filter Nat.Prime).card := by
  let f (j : ℕ) := (extraPair n j).1
  have data {j : ℕ} (hj : j∈extraCenters n D) :
      f j∈(Ioc D n).filter Nat.Prime ∧ center n (f j) (firstOdd n (f j)+2)=j := by
    obtain ⟨_,good⟩ := mem_extra.mp hj
    obtain ⟨dp,pn,nq,pp,qp,lo,hi,late,c⟩ := good
    let p := (extraPair n j).1
    let q := (extraPair n j).2
    change D<p at dp
    change p≤n at pn
    change n<q at nq
    change q.Prime at qp
    change n^2<p*q at lo
    change p*q≤n^2+2*n at hi
    change q≠firstOdd n p at late
    change center n p q=j at c
    have pos : 0<p := by omega
    have odd := Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
    have lower : n^2/p<q := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [mul_comm] using lo)
    have start : n^2<p*firstOdd n p := by
      have low : n^2/p<firstOdd n p := by unfold firstOdd; omega
      simpa [mul_comm] using (Nat.div_lt_iff_lt_mul pos).mp low
    have next : q=firstOdd n p+2 := by
      by_contra failed
      have four : firstOdd n p+4≤q := by unfold firstOdd at *; omega
      have mul := Nat.mul_le_mul_left p four
      nlinarith only [start,hi,mul,dp,half]
    exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨dp,pn⟩,pp⟩,next ▸ c⟩
  apply card_le_card_of_injOn (s:=extraCenters n D) (t:=(Ioc D n).filter Nat.Prime) f
    (fun _ h => (data h).1)
  intro i hi j hj eq
  rw [←(data hi).2,←(data hj).2,eq]

private theorem band_cap : ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, 0<D →
    (((Ioc D (D+H)).filter Nat.Prime).card:ℝ)*Real.log H≤5*H := by
  filter_upwards [FermatPairs.interval_cap,eventually_ge_atTop (1:ℕ)] with H cap pos
  intro D dp
  have upper := cap D (by exact_mod_cast dp)
  have inc : (((Ioc D (D+H)).filter Nat.Prime).card) ≤
      BrunTitchmarsh.primesBetween D ((D:ℝ)+H) := by
    apply card_le_card
    intro p hp
    obtain ⟨r,pr⟩ := mem_filter.mp hp
    obtain ⟨low,high⟩ := mem_Ioc.mp r
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by simpa using low.le, by simpa [←Nat.cast_add] using high⟩,pr⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr inc)
    (Real.log_nonneg (by exact_mod_cast pos))).trans upper

/-- The true error after the first pairs is at most 5H/log H even
when the geometric bound is too large to give any information. -/
theorem log_error : ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, 2≤D → H≤D →
    ((extraCenters (D+H) D).card:ℝ)*Real.log H≤5*H := by
  filter_upwards [band_cap,eventually_ge_atTop (1:ℕ)] with H cap pos
  intro D d2 half
  have fit := extra_by_columns (n:=D+H) d2 (by omega)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr fit)
    (Real.log_nonneg (by exact_mod_cast pos))).trans (cap D (by omega))

/-- A sufficient lower bound on preliminary survivors, uniform in every
location and independent of any primality test in the original row. -/
theorem positive_of_rough_mass : ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, H≤D →
    10*(H:ℝ)<(((window (D+H)).filter (fun m => m.Coprime D.factorial)).card:ℝ)*Real.log H →
    ∃ p∈window (D+H), p.Prime := by
  filter_upwards [band_cap,log_error,eventually_ge_atTop (8:ℕ)] with H cap err pos
  intro D half enough
  let n := D+H
  have cube : n^2+2*n<(D+1)^3 := by
    have sq := Nat.pow_le_pow_left (show n≤2*D by dsimp [n]; omega) 2
    have cub := Nat.mul_le_mul_right (D^2) (show 8≤D by omega)
    dsimp [n] at *
    nlinarith only [sq,cub,half,Nat.zero_le (D^2)]
  have cnt := column_identity (by omega : 2≤D) (by dsimp [n]; omega : D≤n) cube
  have sub : (firstPrimes n D).card≤((Ioc D n).filter Nat.Prime).card := by
    apply card_le_card
    intro p hp
    obtain ⟨h,pr,_⟩ := mem_first.mp hp
    exact mem_filter.mpr ⟨h,pr⟩
  have bc := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sub : ((firstPrimes n D).card:ℝ)≤_)
    (Real.log_nonneg (show (1:ℝ)≤H by exact_mod_cast (show 1≤H by omega)))).trans (cap D (by omega))
  have ec := err D (by omega) half
  change 10*(H:ℝ)<(((window n).filter (fun m => m.Coprime D.factorial)).card:ℝ)*Real.log H at enough
  rw [cnt] at enough
  push_cast at enough
  have prime_pos : 0<((window n).filter Nat.Prime).card := by
    by_contra! zero
    rw [show ((window n).filter Nat.Prime).card=0 by omega] at enough
    change ((extraCenters n D).card:ℝ)*Real.log H≤5*H at ec
    norm_num at enough
    nlinarith only [enough,bc,ec]
  obtain ⟨p,hp⟩ := card_pos.mp prime_pos
  exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

#print axioms positive_of_rough_mass
#print axioms first_by_gap
#print axioms extra_by_columns
#print axioms log_error
end LocalLegendre.FermatExtraColumns
