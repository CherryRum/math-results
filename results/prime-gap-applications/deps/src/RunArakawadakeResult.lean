import RunArakawadakeRows
noncomputable section
namespace LocalLegendre.RunArakawadake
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


theorem size :
    ∀ᶠ N : ℕ in atTop,1536^2*(log N)^2≤(N:ℝ) := by
  have t := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 0,
    t.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/1536^2))] with N n k
  change (log N)^2/(1*(N:ℝ)+0)≤1/1536^2 at k
  rw [one_mul,add_zero,div_le_div_iff₀ (by positivity) (by norm_num)] at k
  linarith only [k]

theorem compare (n : 8≤N) (h : r∈Ico N (2*N)) :
    1≤ log N ∧ log r≤2*log N ∧ 0<(N:ℝ) ∧ (N:ℝ)≤ r := by
  obtain ⟨i,j⟩ := mem_Ico.mp h
  have p : 0< r := by omega
  have y : log r≤ log ((N:ℝ)^2) := log_le_log (by positivity)
    (by exact_mod_cast (show r≤N^2 by nlinarith))
  rw [log_pow,Nat.cast_ofNat] at y
  exact ⟨(tall (by omega : 4≤N)).1,y,by exact_mod_cast (show 0<N by omega),by exact_mod_cast i⟩

theorem tiny (p : 1536^2*(log N)^2≤(N:ℝ)) (n : 8≤N) (h : r∈Ico N (2*N)) :
    (full r)^2≤(log N)^2/N := by
  obtain ⟨l,q,y,u⟩ := compare n h
  have k : 4≤ r := by have := (mem_Ico.mp h).1;omega
  have t : full r≤1536*(log N)^2/N := (bound k).trans
    (div_le_div₀ (by positivity)
      (by linarith only [pow_le_pow_left₀ (log_natCast_nonneg _) q 2]) y u)
  have s : 0≤ full r := nonnegative _ _
  refine le_trans (pow_le_pow_left₀ s t 2) ?_
  field_simp
  linarith only [p,mul_le_mul_of_nonneg_right p (sq_nonneg (log N))]

theorem total : ∀ᶠ N : ℕ in atTop,
    ∀ (w : ℕ) (S : Finset ℕ) (R A B : ℕ → ℕ),Panel N w S R A B →
      ∑i∈S,(rest (A i) (B i))^2≤ w*(log N)^2 := by
  filter_upwards [size] with N p w S R A B f
  have y := sum_le_sum (s:=Ico N (2*N)) (fun _ h => tiny p f.start h)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*N-N=N by omega,mul_div_cancel₀ _
    (by have := f.start;exact_mod_cast (show N≠0 by omega))] at y
  exact (allRows f).trans (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg _))

#print axioms size
#print axioms compare
#print axioms tiny
#print axioms total
end LocalLegendre.RunArakawadake
