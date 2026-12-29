import RunNamiLength
noncomputable section
namespace LocalLegendre.RunNami
open Finset Filter MeasureTheory PrimeGaps
open scoped Topology Classical ContDiff ComplexConjugate Real ArithmeticFunction
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {m : ℝ → ℂ} {T D E c h : ℝ} {S : Finset ℕ} {b x : ℕ → ℝ}
open PrimeGaps.PositiveSide
variable {k : ℝ → ℂ}
open Wings Real
variable {r n H M N : ℕ} {δ ε : ℝ}
variable {B : ℝ}
variable {G : ℝ} {s : ℕ}
open RunClove RunThyme RunTulsi
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}
variable (F : ℕ → ContDiffBump (0:ℝ))
variable {L w : ℕ → ℝ}
variable {len : ℕ → ℕ}
variable {C : ℝ}

variable {A α : ℝ} {i : ℕ}

variable {u v z : ℝ} {q j : ℕ}

variable {J K : ℕ} {a b : ℝ} {P Q : ℕ → ℝ}

def error (r J K : ℕ) :=
  (candidates J K).card*(2*log r/r) - ((K:ℝ)-J)/r

theorem correction (p : 4 ≤ r) (v : Segment r J K) :
    |error r J K - weighted r J K| ≤ 400*(log r)^2/r := by
  let S := (Ioc J K).filter fun n => ¬ n.Prime
  have m : ∀ n ∈ S, r^2 < n ∧ n ≤ (r+1)^2 ∧ ¬ n.Prime := by
    intro n h
    obtain ⟨e,i⟩ := mem_filter.mp h
    obtain ⟨l,t⟩ := mem_Ioc.mp e
    exact ⟨v.1.trans_lt l,t.trans v.2.2.le,i⟩
  have y := higher p S m
  have z : 0 ≤ ∑ n ∈ S, wt n := sum_nonneg fun i _ => wt_nonneg _
  obtain ⟨i,j⟩ := abs_le.mp (primes_error p v)
  obtain ⟨a,b⟩ := abs_le.mp (length (by omega) v)
  have f : 4*log r/r + 6/r + 384*(log r)^2/r ≤ 400*(log r)^2/r := by
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith only [(tall p).1]) (by positivity)
  have t : 0 ≤ 384*(log r)^2/r := by positivity
  have k : (∑ n ∈ Ioc J K, wt n) = (∑ n ∈ candidates J K, wt n) + ∑ n ∈ S, wt n :=
    (sum_filter_add_sum_filter_not _ Nat.Prime wt).symm
  rw [error,weighted,k,abs_le]
  constructor <;> linarith only [a,b,i,j,y,z,f,t]

theorem change (n : 4 ≤ N) (l : N ≤ r) (h : r < 2*N) (v : Segment r J K) :
    |error r J K - weighted r J K| ≤ 1600*(log N)^2/N := by
  have i : 0 < N := by omega
  have t := log_le_log (Nat.cast_pos.mpr (i.trans_le l)) (Nat.cast_le.mpr h.le)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at t
  have w := log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ N by exact_mod_cast (show 2 ≤ N by omega))
  refine (correction (n.trans l) v).trans (div_le_div₀ (by positivity) ?_ (by positivity)
    (Nat.cast_le.mpr l))
  linarith only [pow_le_pow_left₀ (log_natCast_nonneg r) (by linarith : log r ≤ 2*log N) 2]

#print axioms correction
#print axioms change
end LocalLegendre.RunNami
