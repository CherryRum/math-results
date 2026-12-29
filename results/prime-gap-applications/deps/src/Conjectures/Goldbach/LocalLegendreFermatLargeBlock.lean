import Conjectures.Goldbach.LocalLegendreFermatShortBlocks

namespace LocalLegendre.FermatAdaptive
open Finset LocalGoldbach.SquareRichIntervals

set_option maxRecDepth 16384 in
/-- The finite computation concerns only 1024 potential wheel factors. -/
theorem gain_1024 : gain 1024=2^45 := by
  let F := Nat.factorial 46
  have eq : band 1024=(Ioc 1024 2048).filter (fun p => p.Coprime F) := by
    apply filter_congr
    intro p hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hp
    constructor
    · intro pr; exact pr.coprime_factorial_of_lt (by omega)
    · intro cp; by_contra np
      have z := (Nat.coprime_factorial_iff (by omega : p≠1)).mp cp
      have small := Nat.minFac_sq_le_self (by omega) np
      have bound := Nat.pow_le_pow_left z 2
      norm_num at bound
      omega
  have h : (band 1024).card=137 := eq ▸ (by decide +kernel)
  rw [gain,h]

private def Captures (N k : ℕ) := ∃ J ⊆ range N, N≤196*J.card ∧ ∀ j∈J,
    chosen k (N+j) ⊆ primes (N+j) ∧
    10^8*((primes (N+j)) \ chosen k (N+j)).card ≤ (primes (N+j)).card ∧
    N≤32768*(chosen k (N+j)).card

private theorem transfer {N : ℕ} (big : 2^128≤N) (idx : index N=1024)
    (den : LocalGoldbach.SquareClosePairs.densityDenom N≤16384) : Captures N 1024 := by
  let D := LocalGoldbach.SquareClosePairs.densityDenom N
  obtain ⟨dp,fit,joint⟩ := explicit_joint big
  let J := (range N).filter (fun j => N≤(primes (N+j)).card*D)
  have many : N≤196*J.card := (joint D dp fit).1.trans (Nat.mul_le_mul_left _ (card_le_card (by
    intro j hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩)))
  refine ⟨J,filter_subset ..,many,?_⟩
  intro j hj
  obtain ⟨jl,rich⟩ := mem_filter.mp hj
  have jn := mem_range.mp jl
  obtain ⟨sub,miss⟩ := single_row (N:=N) (by rw [idx]; decide) (Nat.le_add_right N j)
  rw [idx,gain_1024] at miss
  rw [idx] at sub
  let bad := ((primes (N+j)) \ chosen 1024 (N+j)).card
  let P := (primes (N+j)).card
  let C := (chosen 1024 (N+j)).card
  have cnt : C+bad=P := (Nat.add_comm ..).trans (card_sdiff_add_card_eq_card sub)
  have mass : N≤P*16384 := rich.trans (Nat.mul_le_mul_left _ den)
  change 2^45*bad≤3*(N+j) at miss
  refine ⟨sub,?_,?_⟩
  · change 10^8*bad≤P; omega
  · change N≤32768*C; omega

set_option exponentiation.threshold 4096 in
theorem explicit_block :
    let N : ℕ := 2^4096
    ∃ J ⊆ range N, N≤196*J.card ∧ ∀ j∈J,
      chosen 1024 (N+j) ⊆ primes (N+j) ∧
      10^8*((primes (N+j)) \ chosen 1024 (N+j)).card ≤ (primes (N+j)).card ∧
      N≤32768*(chosen 1024 (N+j)).card := by
  let N : ℕ := 2^4096
  have big : 2^128≤N := Nat.pow_le_pow_right (n:=2) (by decide) (show 128≤4096 by decide)
  have idx : index N=1024 := by
    have id : 2^4096=(16:ℕ)^1024 := by
      calc _ = (2^4:ℕ)^1024 := (pow_mul (2:ℕ) 4 1024)
           _ = _ := by rw [show (2:ℕ)^4=16 by decide]
    unfold index N; rw [id,Nat.log_pow (by decide : 1<16)]
  apply transfer big idx
  apply Nat.ceil_le.mpr
  have h := log_scale (N:=N) ((Nat.one_le_pow 128 2 (by decide)).trans big)
  rw [idx] at h
  exact h.trans (by norm_num)

#print axioms gain_1024
#print axioms explicit_block
end LocalLegendre.FermatAdaptive
