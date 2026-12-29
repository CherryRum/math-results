module

public import Conjectures.Goldbach.LocalLegendrePrimitiveRoots

@[expose] public section
namespace LocalGoldbach.PrimitiveRoots
open Finset CollisionBound

theorem window_parity {n : ℕ} (J : Finset ℕ)
    (hJ : ∀ m ∈ J, n^2<m ∧ m<(n+1)^2 ∧ m%8=7 ∧ (∀ a k : ℕ, 2≤k → m≠a^k)) :
    (∑ m ∈ J, (marked n m).card) ≡ (J.filter Nat.Prime).card [MOD 2] := by
  rw [show (J.filter Nat.Prime).card = ∑ m ∈ J, (if m.Prime then 1 else 0) by simp]
  apply Nat.ModEq.sum
  intro m hm
  obtain ⟨lo,hi,h7,hn⟩ := hJ m hm
  have test := parity_test lo hi h7 hn
  by_cases hp : m.Prime
  · simpa [hp,Nat.ModEq] using Nat.odd_iff.mp (test.mpr hp)
  · have := mt test.mp hp
    rw [Nat.odd_iff] at this
    simp [hp,Nat.ModEq]; omega

/-- Two distinct kth powers with k at least two cannot lie in one open square gap. -/
theorem same_power_in_gap {a b n k : ℕ} (hk : 2≤k)
    (la : n^2<a^k) (ha : a^k<(n+1)^2) (lb : n^2<b^k) (hb : b^k<(n+1)^2) : a=b := by
  wlog hab : a≤b generalizing a b
  · exact (this lb hb la ha (by omega)).symm
  by_contra ne
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  have ap : 0<a := by by_contra! h; simp [show a=0 by omega] at la
  have big : a^(j+2)≤(a^(j+1))^2 := by
    rw [←pow_mul]; apply Nat.pow_le_pow_right ap; omega
  have gap : n<a^(j+1) := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) (la.trans_le big)
  have aj : 1≤a^j := Nat.one_le_pow _ _ ap
  have step : (a^j)*(a+1)^2 ≤ b^(j+2) := by
    rw [pow_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hab _) (Nat.pow_le_pow_left (by omega) _)
  rw [pow_add] at la
  rw [pow_succ] at gap
  nlinarith only [la,gap,step,aj,hb]

/-- Only odd prime exponents whose seventh-base powers fit below the upper
square need to be considered. -/
def exponents (n : ℕ) : Finset ℕ :=
  (Icc 3 (Nat.log 7 ((n+1)^2-1))).filter Nat.Prime

private theorem power_index {n m : ℕ} (hi : m<(n+1)^2) (h7 : m%8=7)
    {a k : ℕ} (hk : 2≤k) (hm : m=a^k) : ∃ q ∈ exponents n, ∃ b : ℕ, m=b^q := by
  let q := k.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨d,hd⟩ := k.minFac_dvd
  let b := a^d
  have hb : m=b^q := by rw [hm,hd,mul_comm, pow_mul]
  have mod7 : (b:ZMod 8)^q=7 := by
    have h := (ZMod.natCast_eq_natCast_iff' m 7 8).mpr h7
    rw [hb,Nat.cast_pow] at h; exact h
  have ne : q≠2 := by
    intro h; rw [h] at mod7
    exact (by decide +kernel : ∀ z : ZMod 8, z^2≠7) b mod7
  obtain ⟨t,ht⟩ := hq.odd_of_ne_two ne
  rw [ht,pow_succ,pow_mul] at mod7
  have reduce : ∀ u v : ZMod 8, (u^2)^t*v=7 → v=7 := by
    intro u v h
    rw [←pow_mul, Nat.mul_comm 2 t, pow_mul] at h
    exact (by decide +kernel : ∀ z w : ZMod 8, z^2*w=7 → w=7) _ _ h
  have baseMod := (ZMod.natCast_eq_natCast_iff' b 7 8).mp (reduce _ _ mod7)
  have base : 7≤b := by omega
  have bound : 7^q≤(n+1)^2-1 := by have := Nat.pow_le_pow_left base q; omega
  refine ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,Nat.le_log_of_pow_le (by decide) bound⟩,hq⟩,b,hb⟩
  have := hq.two_le; omega

def oddCentres (n W : ℕ) := (centres n W).filter fun m => (marked n m).card%2=1

/-- A uniform lower bound for the actual number of primes in the row, in
terms of odd primitive counts, without any perfect-power filtering. -/
theorem row_bounds (n W : ℕ) :
    primeCount n W ≤ (oddCentres n W).card ∧
      (oddCentres n W).card ≤ primeCount n W + (exponents n).card := by
  classical
  let primes := (centres n W).filter Nat.Prime
  let exc := oddCentres n W \ primes
  have facts {m : ℕ} (h : m∈centres n W) : n^2<m ∧ m<(n+1)^2 ∧ m%8=7 := by
    obtain ⟨hi,h7,_⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Ico.mp hi
    exact ⟨by omega,hi,h7⟩
  have sub : primes ⊆ oddCentres n W := by
    intro m hm
    obtain ⟨hc,hp⟩ := mem_filter.mp hm
    obtain ⟨lo,hi,h7⟩ := facts hc
    apply mem_filter.mpr
    refine ⟨hc,Nat.odd_iff.mp ((parity_test lo hi h7 ?_).mpr hp)⟩
    rintro a k hk rfl
    exact Nat.Prime.not_prime_pow hk hp
  have witness (m : ℕ) (he : m∈exc) : ∃ q ∈ exponents n, ∃ b : ℕ, m=b^q := by
    obtain ⟨ho,hn⟩ := mem_sdiff.mp he
    obtain ⟨hc,hodd⟩ := mem_filter.mp ho
    obtain ⟨lo,hi,h7⟩ := facts hc
    have np : ¬m.Prime := fun hp => hn (mem_filter.mpr ⟨hc,hp⟩)
    by_contra! h
    apply np ((parity_test lo hi h7 ?_).mp (Nat.odd_iff.mpr hodd))
    intro a k hk heq
    obtain ⟨q,hq,b,hb⟩ := power_index hi h7 hk heq
    exact h q hq b hb
  choose f hf hbase using witness
  let lift (m : exc) : exponents n := ⟨f m m.prop,hf m m.prop⟩
  have inj : Function.Injective lift := by
    intro m l eq
    have heq : f m m.prop=f l l.prop := congrArg Subtype.val eq
    obtain ⟨a,ha⟩ := hbase m m.prop
    obtain ⟨b,hb⟩ := hbase l l.prop
    obtain ⟨lm,hm,_⟩ := facts (mem_filter.mp (mem_sdiff.mp m.prop).1).1
    obtain ⟨ll,hl,_⟩ := facts (mem_filter.mp (mem_sdiff.mp l.prop).1).1
    have hk := (mem_Icc.mp (mem_filter.mp (hf l l.prop)).1).1
    rw [heq] at ha
    rw [ha] at lm hm
    rw [hb] at ll hl
    exact Subtype.ext (ha.trans (((same_power_in_gap (by omega) lm hm ll hl) ▸ hb.symm)))
  have bound := card_le_card_of_injective inj
  have size := card_sdiff_add_card_eq_card sub
  change exc.card+primes.card=_ at size
  change primes.card≤_ ∧ _≤primes.card+_
  exact ⟨card_le_card sub,by omega⟩

theorem row_eighteen : oddCentres 18 1={343,359} ∧ primeCount 18 1=1 ∧ exponents 18={3} := by
  decide +kernel

theorem repeated_factor_example : (marked 33 1127).card=2 ∧ 1127=7^2*23 := by decide +kernel

#print axioms row_bounds
#print axioms window_parity
#print axioms row_eighteen
end LocalGoldbach.PrimitiveRoots
