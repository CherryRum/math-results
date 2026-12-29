module

public import Conjectures.Goldbach.LocalLegendreParityWindow
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

@[expose] public section
namespace LocalGoldbach.ThreeSlopeWindow
open Finset LegendreConic PrimitiveRoots

/-- Select one splitting discriminand for each odd residue class. -/
def direction (m : ℕ) : ℤ := if m%4=1 then -1 else if m%8=3 then -2 else 2

theorem direction_cases (m : ℕ) :
    direction m= -1 ∨ direction m= -2 ∨ direction m=2 := by
  unfold direction; split_ifs <;> simp

theorem two_at_prime {m : ℕ} (hp : m.Prime) (ho : Odd m) :
    rootCount m (direction m)=2 := by
  have h := slope_counts_of_prime hp ho
  simp only [Prod.mk.injEq] at h
  have hodd := Nat.odd_iff.mp ho
  unfold direction
  split_ifs with h1 h3
  · rw [h.1,ite_eq_right (by omega)]
  · rw [h.2.1,ite_eq_left (Or.inr h3)]
  · rw [h.2.2,ite_eq_left (Or.inr (by omega))]

/-- There is at most one exceptional centre for each of these exponents. -/
def indices (n : ℕ) := (Icc 3 (Nat.log 3 ((n+1)^2-1))).filter Nat.Prime

def candidate (n q : ℕ) := (Nat.nthRoot q (n^2)+1)^q

def exceptions (n : ℕ) := ((indices n).image (candidate n)).filter
  fun m => m < (n+1)^2 ∧ m%2=1

private theorem hits_exception {n m a k : ℕ} (lo : n^2<m) (hi : m<(n+1)^2)
    (ho : Odd m) (hm : 1<m) (hk : 2≤k) (he : m=a^k) : m∈exceptions n := by
  let q := k.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨d,hd⟩ := k.minFac_dvd
  let b := a^d
  have hb : m=b^q := by rw [he,hd,mul_comm,pow_mul]
  have nq : q≠2 := by
    rintro h
    rw [h] at hb
    by_cases hn : b≤n
    · have := Nat.pow_le_pow_left hn 2; omega
    · have := Nat.pow_le_pow_left (show n+1≤b by omega) 2; omega
  have q2 := hq.two_le
  have base : 3≤b := by
    have hbodd := ho.of_dvd_nat (hb ▸ dvd_pow_self b hq.ne_zero)
    have hmod := Nat.odd_iff.mp hbodd
    by_contra! h
    have : b=1 := by omega
    simp [this] at hb; omega
  have bound : 3^q≤(n+1)^2-1 := by have := Nat.pow_le_pow_left base q; omega
  have hqi : q∈indices n := mem_filter.mpr ⟨mem_Icc.mpr
    ⟨by omega,Nat.le_log_of_pow_le (by decide) bound⟩,hq⟩
  let c := Nat.nthRoot q (n^2)+1
  have lc : n^2<c^q := Nat.lt_pow_nthRoot_add_one hq.ne_zero _
  have cb : c≤b := (Nat.nthRoot_lt_iff hq.ne_zero).mpr (hb ▸ lo)
  have bc := Nat.pow_le_pow_left cb q
  have hci : c^q<(n+1)^2 := bc.trans_lt (hb ▸ hi)
  have same := same_power_in_gap q2 lc hci (hb ▸ lo) (hb ▸ hi)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨q,hqi,show c^q=m by rw [same,hb]⟩,hi,Nat.odd_iff.mp ho⟩

theorem exceptions_spec {n m : ℕ} (lo : n^2<m) (hi : m<(n+1)^2) (ho : Odd m) (hm : 1<m) :
    m∈exceptions n ↔ ∃ a k : ℕ, 2≤k ∧ m=a^k := by
  constructor
  · intro h
    obtain ⟨q,hq,eq⟩ := mem_image.mp (mem_filter.mp h).1
    have := (mem_Icc.mp (mem_filter.mp hq).1).1
    exact ⟨_,q,by omega,eq.symm⟩
  · rintro ⟨a,k,hk,he⟩
    exact hits_exception lo hi ho hm hk he

theorem exception_budget (n : ℕ) : (exceptions n).card ≤ (indices n).card :=
  (card_filter_le ..).trans card_image_le

private theorem four_at_composite {n m : ℕ} (lo : n^2<m) (hi : m<(n+1)^2)
    (ho : Odd m) (hm : 1<m) (hout : m∉exceptions n) (hn : ¬m.Prime) :
    4 ∣ rootCount m (direction m) := by
  have np : ¬IsPrimePow m := by
    rintro ⟨p,k,hp,hk,eq⟩
    by_cases one : k=1
    · rw [one,pow_one] at eq; exact hn (eq ▸ Nat.prime_iff.mpr hp)
    · exact hout (hits_exception lo hi ho hm (by omega) eq.symm)
  exact four_dvd_of_not_prime_power m hm ho np (direction_cases m)

/-- A single quadratic congruence and one sparse row correction give an
exact criterion for every odd centre, including nonsquarefree centres. -/
theorem prime_iff {n m : ℕ} (lo : n^2<m) (hi : m<(n+1)^2) (ho : Odd m) (hm : 1<m) :
    m.Prime ↔ rootCount m (direction m)%4=2 ∧ m∉exceptions n := by
  constructor
  · intro hp
    refine ⟨by rw [two_at_prime hp ho],?_⟩
    intro he
    obtain ⟨a,k,hk,rfl⟩ := (exceptions_spec lo hi ho hm).mp he
    exact Nat.Prime.not_prime_pow hk hp
  · rintro ⟨signal,hout⟩
    by_contra hn
    have := four_at_composite lo hi ho hm hout hn
    omega

/-- Summing roots once on any chosen block gives the parity of its prime
count after deleting the row's exceptional values. -/
theorem block_parity {n : ℕ} (J : Finset ℕ)
    (hJ : ∀ m ∈ J, n^2<m ∧ m<(n+1)^2 ∧ Odd m ∧ 1<m) :
    (∑ m ∈ J \ exceptions n, rootCount m (direction m)) ≡
      2*(J.filter Nat.Prime).card [MOD 4] := by
  classical
  have same : ((J \ exceptions n).filter Nat.Prime)=J.filter Nat.Prime := by
    ext m
    simp only [mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨h,_⟩,hp⟩; exact ⟨h,hp⟩
    · rintro ⟨h,hp⟩
      obtain ⟨lo,hi,ho,hm⟩ := hJ m h
      exact ⟨⟨h,((prime_iff lo hi ho hm).mp hp).2⟩,hp⟩
  rw [←same,show ((J \ exceptions n).filter Nat.Prime).card=
    ∑ m ∈ J \ exceptions n,(if m.Prime then 1 else 0) by simp, Finset.mul_sum]
  apply Nat.ModEq.sum
  intro m h
  obtain ⟨hj,he⟩ := mem_sdiff.mp h
  obtain ⟨lo,hi,ho,hm⟩ := hJ m hj
  by_cases hp : m.Prime
  · simp [hp,two_at_prime hp ho,Nat.ModEq]
  · simpa [hp] using Nat.modEq_zero_iff_dvd.mpr (four_at_composite lo hi ho hm he hp)

#print axioms prime_iff
#print axioms block_parity
end LocalGoldbach.ThreeSlopeWindow
