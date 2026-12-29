import RunHiziridakeEdge
noncomputable section
namespace LocalLegendre.RunHiziridake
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

open RunWarusawa (variance dev)


theorem pointBound (d : 4≤ r) (i : J≤K) (g : K≤J+w) :
    (dev r J K)^2≤(w:ℝ)^2 := by
  have y := card_le_card (filter_subset Nat.Prime (Ioc J K))
  rw [Nat.card_Ioc] at y
  have k : ((candidates J K).card:ℝ)≤ w := by
    exact_mod_cast (show (candidates J K).card≤ w from y.trans (by omega))
  have n : 0≤(K:ℝ)-J := sub_nonneg.mpr (by exact_mod_cast i)
  have z : (K:ℝ)-J≤ w := by linarith only [show (K:ℝ)≤J+(w:ℝ) by exact_mod_cast g]
  have h : 1≤2*log r := by linarith only [(tall d).1]
  have b := (div_le_self n h).trans z
  have v : 0≤((K:ℝ)-J)/(2*log r) := div_nonneg n (by linarith only [h])
  rw [←sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  rw [dev,abs_le]
  constructor <;> linarith only [k,b,v,Nat.cast_nonneg (α:=ℝ) (candidates J K).card]

theorem crossing (f : Family N w S A B) (t : P⊆S) (e : ∀i∈P,((A i).sqrt+1)^2≤B i) :
    ∑i∈P,(dev (A i).sqrt (A i) (B i))^2≤(N:ℝ)^2*w := by
  have l (i) (h : i∈P) := rangeRow f (t h)
  have a (r) (_ : r∈Ico N (2*N)) :
      ((P.filter (fun i => (A i).sqrt=r)).card:ℝ)≤ w := by
    exact_mod_cast count f ((filter_subset _ _).trans t) (fun _ h => e _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
  have c := sum_le_sum a
  simp only [←Nat.cast_sum,sum_card_fiberwise_eq_card_filter,sum_const,nsmul_eq_mul,Nat.card_Ico,
    show 2*N-N=N by omega,filter_true_of_mem l] at c
  simp only [Nat.cast_mul,Nat.cast_id] at c
  have b (i) (h : i∈P) :
      (dev (A i).sqrt (A i) (B i))^2≤(w:ℝ)^2 := by
    have := (mem_Ico.mp (l i h)).1
    have := f.start
    exact pointBound (by omega) (f.width _ (t h)).1 (f.width _ (t h)).2
  refine le_trans (sum_le_sum b) ?_
  rw [sum_const,nsmul_eq_mul]
  have j : (w:ℝ)^2≤N := by exact_mod_cast f.small
  exact (mul_le_mul c j (by positivity) (by positivity)).trans_eq (by ring)

#print axioms pointBound
#print axioms crossing
end LocalLegendre.RunHiziridake
