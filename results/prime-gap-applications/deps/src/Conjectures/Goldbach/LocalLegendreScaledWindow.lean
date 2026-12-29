module

public import Conjectures.Goldbach.LocalLegendreAnchorCorrection

@[expose] public section
namespace LocalGoldbach.RowLCM
open Finset

def initialLabels (n z : ℕ) := (labels n).filter fun d => d ≤ z

def cofactor (z j : ℕ) : Prop := Odd j ∧
  (∀ p : ℕ, p.Prime → p ≤ z → ¬p∣j) ∧
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 2 < a ∧ 2 < b ∧ a≠b ∧ a∣j ∧ b∣j

theorem excess_of_cofactor {j q n z : ℕ} (hj : 0 < j) (jn : j ≤ n) (qp : q.Prime)
    (nq : n < q) (rowmem : q*j∈row n) (good : cofactor z j) :
    q∈(excess n (initialLabels n z)).primeFactors := by
  obtain ⟨_,small,a,b,pa,pb,a2,b2,ab,ad,bd⟩ := good
  let D := initialLabels n z
  have sub : D⊆labels n := filter_subset ..
  have empty : ¬(hits D j).Nonempty := by
    rintro ⟨d,hd⟩
    obtain ⟨inD,div⟩ := mem_filter.mp hd
    obtain ⟨dl,dz⟩ := mem_filter.mp inD
    exact small d (mem_filter.mp dl).2 dz div
  have label (p : ℕ) (pp : p.Prime) (p2 : 2 < p) (d : p∣j) : p∈hits (labels n) j := by
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(Nat.le_of_dvd hj d).trans jn⟩,pp⟩,d⟩
  have count := Finset.one_lt_card.mpr ⟨a,label a pa a2 ad,b,label b pb b2 bd,ab⟩
  have val := surplus_at_multiple qp nq rowmem sub
  rw [ite_eq_right empty] at val
  change (excess n D).factorization q=_ at val
  have v : q^1∣excess n D := (qp.pow_dvd_iff_le_factorization (excess_nz sub)).mpr (by omega)
  exact Nat.mem_primeFactors.mpr ⟨qp,by simpa using v,excess_nz sub⟩

/-- The first two unmerged labels determine the sharp cofactor. -/
def nextOddPrime (z : ℕ) := Nat.find (Nat.exists_infinite_primes (max (z+1) 3))
def firstPair (z : ℕ) := nextOddPrime z * nextOddPrime (nextOddPrime z)

private theorem next_spec (z : ℕ) :
    max (z+1) 3 ≤ nextOddPrime z ∧ (nextOddPrime z).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes _)

private theorem next_min {z p : ℕ} (zp : z < p) (odd : 2 < p) (pp : p.Prime) :
    nextOddPrime z ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes _) ⟨max_le zp odd,pp⟩

private theorem pair_min {z a b : ℕ} (za : z < a) (zb : z < b) (a2 : 2 < a) (b2 : 2 < b)
    (pa : a.Prime) (pb : b.Prime) (ne : a ≠ b) : firstPair z ≤ a*b := by
  rcases lt_or_gt_of_ne ne with h|h
  · have bound := next_min za a2 pa
    exact Nat.mul_le_mul bound (next_min (bound.trans_lt h) b2 pb)
  · have bound := next_min zb b2 pb
    rw [mul_comm a b]
    exact Nat.mul_le_mul bound (next_min (bound.trans_lt h) a2 pa)

theorem pair_facts (z : ℕ) : 2 < firstPair z ∧ cofactor z (firstPair z) := by
  let a := nextOddPrime z
  let b := nextOddPrime a
  obtain ⟨ha,pa⟩ := next_spec z
  obtain ⟨hb,pb⟩ := next_spec a
  have a2 : 2 < a := (le_max_right ..).trans ha
  have b2 : 2 < b := (le_max_right ..).trans hb
  have za : z < a := (le_max_left ..).trans ha
  have ab : a < b := (le_max_left ..).trans hb
  change 2 < a*b ∧ cofactor z (a*b)
  refine ⟨by nlinarith, (pa.odd_of_ne_two (by omega)).mul (pb.odd_of_ne_two (by omega)),?_,
    a,b,pa,pb,a2,b2,ab.ne,dvd_mul_right ..,dvd_mul_left ..⟩
  intro p prime pz div
  rcases prime.dvd_mul.mp div with h|h
  · have := (Nat.prime_dvd_prime_iff_eq prime pa).mp h; omega
  · have := (Nat.prime_dvd_prime_iff_eq prime pb).mp h; omega

private theorem locate_at_pair {n q z : ℕ} (prime : q.Prime) (large : n < q)
    (dv : q∣excess n (initialLabels n z)) :
    ∃ j, q*j∈row n ∧ firstPair z ≤ j := by
  obtain ⟨j,_,hm,a,ha,b,hb,za,zb,ne,cap⟩ := excess_pair (filter_subset ..)
    (fun d hd dz => mem_filter.mpr ⟨hd,dz⟩) prime large dv
  obtain ⟨la,pa⟩ := mem_filter.mp ha
  obtain ⟨lb,pb⟩ := mem_filter.mp hb
  exact ⟨j,hm,(pair_min za zb (mem_Icc.mp la).1 (mem_Icc.mp lb).1 pa pb ne).trans cap⟩

/-- Moving the cutoff from the upper end of the rescaled square gap to its
lower end leaves exactly the primes of that smaller interval uncorrected. -/
theorem sharp_support {z n q : ℕ} (big : 3*firstPair z ≤ n) :
    (q∈(excess n (initialLabels n z)).primeFactors ∧ n^2 / firstPair z < q) ↔
      q.Prime ∧ n^2 < q*firstPair z ∧ q*firstPair z < (n+1)^2 := by
  let j := firstPair z
  obtain ⟨j2,good⟩ := pair_facts z
  change 2 < j at j2
  change 3*j ≤ n at big
  have jp : 0 < j := by omega
  have cap : 3*n ≤ n^2/j := (Nat.le_div_iff_mul_le jp).mpr (by
    nlinarith only [Nat.mul_le_mul_left n big])
  constructor
  · rintro ⟨factor,cut⟩
    change n^2/j < q at cut
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp factor
    obtain ⟨k,hk,lb⟩ := locate_at_pair prime (by omega) dv
    have high := (mem_Ioo.mp (mem_filter.mp hk).1).2
    have low := (Nat.div_lt_iff_lt_mul jp).mp cut
    change j ≤ k at lb
    have same : j=k := by
      by_contra neq
      have step := Nat.mul_le_mul_left q (show j+1 ≤ k by omega)
      nlinarith only [step,high,low,show 2*n+1 ≤ q by omega]
    exact ⟨prime,low,by change q*j < _; rw [same]; exact high⟩
  · rintro ⟨prime,low,high⟩
    have cut := (Nat.div_lt_iff_lt_mul jp).mpr low
    have large : n < q := by omega
    have odd := (prime.odd_of_ne_two (by omega)).mul good.1
    have rowmem : q*firstPair z∈row n := mem_filter.mpr ⟨mem_Ioo.mpr ⟨low,high⟩,Nat.odd_iff.mp odd⟩
    exact ⟨excess_of_cofactor jp (by omega) prime large rowmem good,cut⟩

/-- Exact recovery at the lower endpoint holds precisely when the scaled
interval is prime-free. At the upper endpoint it always holds. -/
theorem sharp_endpoints {n z : ℕ} (big : 3*firstPair z ≤ n) :
    let j := firstPair z
    let D := initialLabels n z
    (mass (row n)*correction n (n^2/j) D = estimate n D * mass ((row n).filter Nat.Prime) ↔
      ¬ ∃ q : ℕ, q.Prime ∧ n^2 < q*j ∧ q*j < (n+1)^2) ∧
    mass (row n)*correction n (((n+1)^2-1)/j) D = estimate n D * mass ((row n).filter Nat.Prime) := by
  let j := firstPair z
  have j2 := (pair_facts z).1
  change 2 < j at j2
  change 3*j ≤ n at big
  have jp : 0 < j := by omega
  have n2 : 2 ≤ n := by omega
  constructor
  · rw [recovery_iff_support (D:=initialLabels n z) (t:=n^2/j) n2 (filter_subset ..) (Nat.div_le_self ..)]
    constructor
    · rintro bound ⟨q,prime,lo,hi⟩
      obtain ⟨f,cut⟩ := (sharp_support big).mpr ⟨prime,lo,hi⟩
      exact (not_lt_of_ge (bound q f)) cut
    · intro none q factor
      by_contra! cut
      exact none ⟨q,(sharp_support big).mp ⟨factor,cut⟩⟩
  · have upper : ((n+1)^2-1)/j ≤ n^2 := by
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul jp).mpr
      have scale := Nat.mul_le_mul_left (n^2+1) (show 3 ≤ j by omega)
      have sq := Nat.mul_le_mul_left n n2
      nlinarith only [scale,sq,Nat.sub_le ((n+1)^2) 1]
    apply recover_of_support n2 (filter_subset ..) upper
    intro q factor
    by_contra! cut
    have small := Nat.div_le_div_right (c:=j) (show n^2 ≤ (n+1)^2-1 by
      have : n^2+1 ≤ (n+1)^2 := by nlinarith
      omega)
    obtain ⟨_,_,top⟩ := (sharp_support big).mp ⟨factor,small.trans_lt cut⟩
    have large := (Nat.div_lt_iff_lt_mul jp).mp cut
    change q*j < (n+1)^2 at top
    let u := (n+1)^2
    change q*j < u at top
    change u-1 < q*j at large
    omega

/-- Primes in the open interval (n²/j,(n+1)²/j), using integer endpoints. -/
def scaledPrimes (n j : ℕ) :=
  (Ioc (n^2/j) (((n+1)^2-1)/j)).filter Nat.Prime

theorem mem_scaledPrimes {n j q : ℕ} (jp : 0 < j) :
    q∈scaledPrimes n j ↔ q.Prime ∧ n^2 < q*j ∧ q*j < (n+1)^2 := by
  unfold scaledPrimes
  rw [mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul jp,Nat.le_div_iff_mul_le jp]
  let u := (n+1)^2
  have pos : 0 < u := by dsimp [u]; positivity
  change (_ ∧ q*j ≤ u-1) ∧ _ ↔ _ ∧ _ ∧ q*j < u
  have high : q*j ≤ u-1 ↔ q*j < u := by omega
  rw [high]; tauto

private theorem pair_valuation {n z q : ℕ} (big : 3*firstPair z ≤ n)
    (mem : q∈scaledPrimes n (firstPair z)) :
    (excess n (initialLabels n z)).factorization q = 1 := by
  let a := nextOddPrime z
  let b := nextOddPrime a
  let j := firstPair z
  obtain ⟨aBound,pa⟩ := next_spec z
  obtain ⟨bBound,pb⟩ := next_spec a
  have za : z < a := (le_max_left ..).trans aBound
  have a2 : 2 < a := (le_max_right ..).trans aBound
  have ab : a < b := (le_max_left ..).trans bBound
  have b2 : 2 < b := (le_max_right ..).trans bBound
  have j2 := (pair_facts z).1
  change 2 < j at j2
  change 3*j ≤ n at big
  obtain ⟨prime,lo,hi⟩ := (mem_scaledPrimes (by omega : 0 < j)).mp mem
  have cap : 3*n ≤ n^2/j := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    nlinarith only [Nat.mul_le_mul_left n big])
  have cut := (Nat.div_lt_iff_lt_mul (by omega : 0 < j)).mpr lo
  have nq : n < q := by omega
  have good := (pair_facts z).2
  have rowmem : q*j∈row n := mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi⟩,
    Nat.odd_iff.mp ((prime.odd_of_ne_two (by omega)).mul good.1)⟩
  have val := surplus_at_multiple prime nq rowmem (show initialLabels n z ⊆ labels n from filter_subset ..)
  have empty : ¬(hits (initialLabels n z) j).Nonempty := by
    rintro ⟨d,hd⟩
    obtain ⟨h,div⟩ := mem_filter.mp hd
    obtain ⟨lab,dz⟩ := mem_filter.mp h
    exact good.2.1 d (mem_filter.mp lab).2 dz div
  rw [ite_eq_right empty] at val
  have both : hits (labels n) j = {a,b} := by
    ext d
    constructor
    · intro hd
      obtain ⟨hd,div⟩ := mem_filter.mp hd
      have primeD := (mem_filter.mp hd).2
      rcases primeD.dvd_mul.mp (show d∣a*b from div) with h|h
      · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq primeD pa).mp h))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq primeD pb).mp h)))
    · intro h
      have label (p : ℕ) (pp : p.Prime) (p2 : 2 < p) (dv : p∣j) : p∈hits (labels n) j := by
        have le := Nat.le_of_dvd (by omega : 0 < j) dv
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨p2,by omega⟩,pp⟩,dv⟩
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact label _ pa a2 (dvd_mul_right ..)
      · exact label _ pb b2 (dvd_mul_left ..)
  change (excess n (initialLabels n z)).factorization q = _ at val
  simpa [both,ab.ne] using val

/-- The only missing multiplier is exactly the product of primes in the
rescaled interval, each with exponent one. -/
theorem two_interval_identity {n z : ℕ} (big : 3*firstPair z ≤ n) :
    let j := firstPair z
    let D := initialLabels n z
    mass (row n) * correction n (n^2/j) D * mass (scaledPrimes n j) =
      estimate n D * mass ((row n).filter Nat.Prime) := by
  let j := firstPair z
  let t := n^2/j
  let D := initialLabels n z
  have j2 := (pair_facts z).1
  change 2 < j at j2
  change 3*j ≤ n at big
  have n2 : 2 ≤ n := by omega
  have rems : (excess n D).primeFactors.filter (fun q => t < q) = scaledPrimes n j := by
    ext q
    exact mem_filter.trans ((sharp_support big).trans (mem_scaledPrimes (by omega : 0 < j)).symm)
  have split := split_correction (t:=t) n2 (D:=D) (filter_subset ..) (Nat.div_le_self ..)
  rw [rems] at split
  have prodEq : (∏ p∈scaledPrimes n j,p^(excess n D).factorization p) = mass (scaledPrimes n j) := by
    apply prod_congr rfl
    intro p hp
    rw [pair_valuation big hp,pow_one]
  rw [prodEq] at split
  have e := Nat.div_mul_cancel (content_dvd_estimate n D)
  change excess n D * content n (row n) = estimate n D at e
  change mass (row n) * correction n t D * mass (scaledPrimes n j) = estimate n D * _
  rw [←e,split,factor_row n2 (fun _ h => h)]; ring

#print axioms two_interval_identity
#print axioms sharp_support
#print axioms sharp_endpoints
end LocalGoldbach.RowLCM
