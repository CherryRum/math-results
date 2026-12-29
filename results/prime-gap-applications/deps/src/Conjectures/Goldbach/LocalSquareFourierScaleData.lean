module
public import Conjectures.Goldbach.LocalSquareFourierBatchData
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section
namespace LocalGoldbach.SquareFourierScale
open Finset SquareFourierBatch SquareFourierExample

private theorem prefix_length (a : List ℤ) (s : ℤ) :
    (prefixSums s a).length = a.length+1 := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => simp [prefixSums, ih, Nat.add_comm]

/-- Zip the two padded prefix lists to compute every box coefficient without
a fresh list lookup for each output position. -/
def zippedBox (h : ℕ) (a : List ℤ) : List ℤ :=
  let p := prefixSums 0 a
  List.zipWith (·-·)
    (p.tail ++ List.replicate (h-1) (p.getD a.length 0))
    (List.replicate (h-1) 0 ++ p.take a.length)

theorem zippedBox_eq_boxPass {h : ℕ} (hh : 0 < h) (a : List ℤ) :
    zippedBox h a = boxPass h a := by
  rw [← prefixBox_eq_boxPass]
  let p := prefixSums 0 a
  have hp : p.length = a.length+1 := prefix_length a 0
  have htail : p.tail.length = a.length := by simp [List.length_tail, hp]
  have htake : (p.take a.length).length = a.length := by simp [hp]
  apply List.ext_getElem
  · simp only [zippedBox, prefixBox, List.length_zipWith, List.length_append, List.length_replicate,
      List.length_map, List.length_range]
    change min (p.tail.length+(h-1)) (h-1+(p.take a.length).length) = _
    rw [htail, htake, Nat.add_comm (h-1), min_self]
    omega
  · intro k hk hk'
    have hka : k < a.length+h-1 := by simpa [prefixBox] using hk'
    simp only [zippedBox, prefixBox, List.getElem_zipWith, List.getElem_map, List.getElem_range]
    change (p.tail ++ List.replicate (h-1) (p.getD a.length 0))[k]'_ -
      (List.replicate (h-1) 0 ++ p.take a.length)[k]'_ =
      p.getD (min (k+1) a.length) 0 - p.getD (min (k+1-h) a.length) 0
    have hleft : (p.tail ++ List.replicate (h-1) (p.getD a.length 0))[k]'(by
        simp [htail]; omega) = p.getD (min (k+1) a.length) 0 := by
      by_cases hl : k < a.length
      · rw [List.getElem_append_left (by simpa only [htail] using hl), List.getElem_tail,
          min_eq_left (by omega), List.getD_eq_getElem p 0 (by omega)]
      · rw [List.getElem_append_right (by rw [htail]; omega), List.getElem_replicate,
          min_eq_right (by omega)]
    have hright : (List.replicate (h-1) 0 ++ p.take a.length)[k]'(by
        simp [htake]; omega) = p.getD (min (k+1-h) a.length) 0 := by
      by_cases hr : k < h-1
      · rw [List.getElem_append_left (by simpa only [List.length_replicate] using hr),
          List.getElem_replicate, show k+1-h = 0 by omega, zero_min]
        cases a <;> rfl
      · rw [List.getElem_append_right (by simpa only [List.length_replicate] using Nat.le_of_not_gt hr),
          List.getElem_take, min_eq_left (by omega),
          List.getD_eq_getElem p 0 (by omega)]
        simp only [List.length_replicate, show k-(h-1) = k+1-h by omega]
    rw [hleft, hright]

theorem prime_iff_coprime_factorial {n m : ℕ} (hl : n^2 < m) (hu : m < (n+1)^2)
    (hn : 0 < n) : Nat.Prime m ↔ Nat.Coprime m n.factorial := by
  have hm : n < m := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt hl
  constructor
  · intro hp
    exact (hp.coprime_iff_not_dvd).mpr (fun h => hm.not_ge (hp.dvd_factorial.mp h))
  · intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro a ha hs hdiv
    have han : a ≤ n := hs.trans (Nat.lt_succ_iff.mp ((Nat.sqrt_lt'.mpr hu)))
    have hd : a ∣ n.factorial := Nat.dvd_factorial (by omega) han
    have h : a ∣ 1 := by simpa only [Nat.Coprime.gcd_eq_one hc] using Nat.dvd_gcd hdiv hd
    exact (by omega : a ≠ 1) (Nat.dvd_one.mp h)

/-- The factorial is evaluated once and shared by all coefficients. -/
def primeModel (n : ℕ) (numerator denominator : ℤ) : List ℤ :=
  let F := n.factorial
  (List.range (2*n)).map fun j =>
    (if Nat.Coprime (n^2+j+1) F then numerator else 0)-denominator

theorem primeModel_length (n : ℕ) (a d : ℤ) : (primeModel n a d).length = 2*n := by
  simp [primeModel]

example : zippedBox 3 [1,2,3] = [1,3,6,5,3] := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 600000 in
theorem model_energy_65536 :
    ((zippedBox 65537 (primeModel 65536 (693*16) 500)).map (fun x => x^2)).sum <
      22*(500*65537:ℤ)^2 := by
  decide +kernel

#print axioms model_energy_65536
end LocalGoldbach.SquareFourierScale
