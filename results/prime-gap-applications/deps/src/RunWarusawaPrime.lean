import RunArakawadakeResult
noncomputable section
namespace LocalLegendre.RunWarusawa
open Finset Filter Real MeasureTheory
open PrimeGaps (RealWeil)
open scoped ContDiff ComplexConjugate Real ArithmeticFunction
open RunNami
open PrimeGaps.Wings (wt wt_nonneg)
open RunClove RunThyme
open RunTulsi (kernel)
variable {J K U V s : ℕ} {Y α u v : ℝ} {S : Finset ℕ} {x : ℕ → ℝ}
open scoped Classical Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {N n m p q r M D d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C δ κ ρ θ : ℝ}


variable {R A B : ℕ → ℕ}
open RunKitadake (Around)

open RunAinodake (Size fit bounds Place Spaced rad scale step)
open RunTulsi (shrink swap)

variable {w : ℕ}

open RunShiomidake (Panel)

open RunArakawadake (rest residual)


def dev (r J K : ℕ) := ((candidates J K).card:ℝ)-((K:ℝ)-J)/(2*log r)

theorem delta (p : 4≤ r) (v : Segment r J K) :
    |error r J K-(weighted r J K-rest J K)|≤(4*log r+6)/r := by
  have k : (∑n∈Ioc J K,wt n)=(∑n∈candidates J K,wt n)+rest J K :=
    (sum_filter_add_sum_filter_not _ Nat.Prime wt).symm
  rw [error,weighted,k,add_div,abs_le]
  obtain ⟨a,b⟩ := abs_le.mp (primes_error p v)
  obtain ⟨i,j⟩ := abs_le.mp (length (by omega) v)
  constructor <;> linarith only [a,b,i,j]

theorem individual (p : 8≤N) (y : r∈Ico N (2*N)) (v : Segment r J K) :
    log N*|dev r J K|≤N*|weighted r J K|+N*rest J K+7*log N := by
  have a := (mem_Ico.mp y).1
  have b : (r:ℝ)≤2*N := by exact_mod_cast (mem_Ico.mp y).2.le
  have m : 4≤ r := by omega
  obtain ⟨l,u,q,f⟩ := RunArakawadake.compare p y
  have g := log_le_log q f
  have t : 0< log r := by linarith only [l,g]
  have j := q.trans_le f
  have k : 2*log r*|dev r J K|=(r:ℝ)*|error r J K| := by
    have d : 2*log r*dev r J K=(r:ℝ)*error r J K := by
      unfold dev error
      field_simp
    simpa only [abs_mul,abs_of_pos j,abs_of_pos (show 0<2*log r by positivity)]
      using congrArg abs d
  have e : |error r J K|≤|weighted r J K|+rest J K+(4*log r+6)/r := by
    have d := (abs_sub_le (error r J K) (weighted r J K-rest J K) 0)
    simp only [sub_zero] at d
    have z := abs_sub (weighted r J K) (rest J K)
    rw [abs_of_nonneg (RunArakawadake.nonnegative J K)] at z
    linarith only [d,z,delta m v]
  have d := mul_le_mul_of_nonneg_left e j.le
  rw [mul_add,mul_div_cancel₀ _ j.ne'] at d
  linarith only [k,u,l,d,mul_le_mul_of_nonneg_right g (abs_nonneg (dev r J K)),
    mul_le_mul_of_nonneg_right b (add_nonneg (abs_nonneg (weighted r J K))
      (RunArakawadake.nonnegative J K))]

#print axioms delta
#print axioms individual
end LocalLegendre.RunWarusawa
