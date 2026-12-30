import Decoding
namespace NearInteger
open Finset

theorem dyadic (U j : ℕ) : ∑ i ∈ Ico 1 (2^j), U/i ≤ U*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₀ : 0 < 2^j := by positivity
    have h₁ : 2^j ≤ 2^(j+1) := by rw [pow_succ]; omega
    rw [← sum_Ico_consecutive (fun i => U/i) h₀ h₁,Nat.mul_succ]
    refine Nat.add_le_add ih ?_
    calc
      _ ≤ ∑ _i ∈ Ico (2^j) (2^(j+1)), U/(2^j) := by
        exact sum_le_sum fun i hi => Nat.div_le_div_left (mem_Ico.mp hi).1 h₀
      _ = 2^j*(U/2^j) := by
        rw [sum_const,smul_eq_mul,Nat.card_Ico,pow_succ,show 2^j * 2 - 2^j = 2^j by omega]
      _ ≤ U := Nat.mul_div_le U _

def errorBound (X Y : ℕ) := budget X Y * (Nat.log 2 (budget X Y)+1)

theorem positive_count {X Y : ℕ} (hy : 0 < Y) (s : Finset ℕ)
    (h : ∀ n ∈ s, 0 < n ∧ n ≤ X ∧ Close n Y) : s.card ≤ errorBound X Y := by
  apply (concentration hy s h).trans
  apply le_trans _ (dyadic (budget X Y) (Nat.log 2 (budget X Y)+1))
  apply sum_le_sum_of_subset
  intro i hi
  exact mem_Ico.mpr ⟨(mem_Icc.mp hi).1, lt_of_le_of_lt (mem_Icc.mp hi).2
    (Nat.lt_pow_succ_log_self (by decide) _)⟩

#print axioms positive_count
end NearInteger
