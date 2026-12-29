import Conjectures.Goldbach.LocalLegendreBlockTrace
import Conjectures.Goldbach.LocalSquareFourierScaleData

/-! A byte records one candidate offset per row. A single gcd checks a
whole product, and coprimality descends to each factor. -/
namespace LocalLegendre.BlockTrace.PackedRows
open Finset

def product (n code : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (n^2+(code%256+1))*product (n+1) (code/256) k

def check (F n k : ℕ) : List ℕ → Bool
  | [] => true
  | z::zs => decide ((product n z k).Coprime F) && check F (n+k) k zs

theorem row_of_witness {n p : ℕ} (prime : p.Prime) (lo : n^2<p) (hi : p<(n+1)^2) :
    0<rowPrimes n := by
  apply card_pos.mpr
  exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,by nlinarith only [hi]⟩,prime⟩⟩

theorem witness_of_row {n : ℕ} (has : 0<rowPrimes n) :
    ∃p:ℕ, p.Prime ∧ n^2<p ∧ p<(n+1)^2 := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp has
  obtain ⟨h,pr⟩ := mem_filter.mp hp
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  exact ⟨p,pr,lo,by nlinarith only [hi]⟩

def within (D code : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (code%256+1≤D) && within D (code/256) k

def near (n D : ℕ) : Prop := ∃p:ℕ, p.Prime ∧ n^2<p ∧ p<(n+1)^2 ∧ p≤n^2+D

private theorem block_ok {b n k code D : ℕ} (large : D≤2*n)
    (cop : (product n code k).Coprime b.factorial) (cap : within D code k=true) {i : ℕ} (lo : n ≤ i) (hi : i < n+k) (ub : i ≤ b) :
    near i D := by
  induction k generalizing n code with
  | zero => omega
  | succ k ih =>
    rw [product,Nat.coprime_mul_iff_left] at cop
    simp only [within,Bool.and_eq_true,decide_eq_true_eq] at cap
    rcases lo.eq_or_lt with h|h
    · subst i
      let p := n^2+(code%256+1)
      have low : n^2<p := by dsimp [p]; omega
      have high : p<(n+1)^2 := by dsimp [p]; nlinarith only [cap.1,large]
      have valid := (LocalGoldbach.SquareFourierScale.prime_iff_coprime_factorial low high (by omega)).mpr
        (cop.1.coprime_dvd_right (Nat.factorial_dvd_factorial ub))
      exact ⟨p,valid,low,high,Nat.add_le_add_left cap.1 _⟩
    · exact ih (n:=n+1) (code:=code/256) (by omega) cop.2 cap.2 h (by omega)

theorem sound {b n k D : ℕ} (zs : List ℕ) (large : D≤2*n) (valid : check b.factorial n k zs=true)
    (bounds : zs.all (fun z => within D z k)=true)
    {i : ℕ} (lo : n ≤ i) (hi : i < n+k*zs.length) (ub : i ≤ b) : near i D := by
  induction zs generalizing n with
  | nil => simp at hi; omega
  | cons z zs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at valid
    simp only [List.all_cons,Bool.and_eq_true] at bounds
    rw [List.length_cons,Nat.mul_succ] at hi
    by_cases inside : i < n+k
    · exact block_ok large valid.1 bounds.1 lo inside ub
    · exact ih (n:=n+k) (by omega) valid.2 bounds.2 (by omega) (by omega)

end LocalLegendre.BlockTrace.PackedRows
