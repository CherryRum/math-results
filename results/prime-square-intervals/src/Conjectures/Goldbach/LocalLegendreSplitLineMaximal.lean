import Conjectures.Goldbach.LocalLegendreSplitLinePhase

/-! A finite Rademacher–Menshov inequality for an arbitrary height grid, keeping the weight of each zero. The cost depends on the grid depth, not the number of zeros. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
open LocalLegendre.Spectral
namespace LocalLegendre.SplitLine
set_option maxHeartbeats 1100000

def mass (S : Finset ℂ) := ∑ z ∈ S, (zeroMultiplicity z:ℝ)
def total (N i : ℕ) (S : Finset ℂ) := ∑ z ∈ S, raw (N+i) z

theorem mass_mono {S T : Finset ℂ} (h : S ⊆ T) : mass S ≤ mass T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem join_blocks {x y : ℂ} {k r : ℝ} (p : 0 < k) (h : ‖y‖^2 ≤ k*r) :
    ‖x+y‖^2 ≤ (k+1)*(‖x‖^2+r) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
  apply le_of_mul_le_mul_left _ p
  linarith only [sq_nonneg (k*‖x‖-‖y‖),mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ k+1)]

theorem maximal_grid {N : ℕ} {K : ℝ} (p : 0 ≤ K) (d : ℕ) (S : Finset ℂ)
    (cost : ∀ A ⊆ S, ∑ i ∈ range N, ‖total N i A‖^2 ≤ K * mass A)
    (b : ℕ → ℝ) (mon : Monotone b) :
    ∃ E : ℕ → ℝ, (∀ i, 0 ≤ E i) ∧
      (∑ i ∈ range N, E i) ≤ (d+1:ℝ)*K*mass S ∧
      ∀ i j : ℕ, j < 2^d →
        ‖total N i (S.filter fun z => z.im ≤ b j)‖^2 ≤ (d+1:ℝ)*E i := by
  induction d generalizing S b with
  | zero =>
    let A := S.filter fun z => z.im ≤ b 0
    have sub : A ⊆ S := filter_subset ..
    refine ⟨fun i => ‖total N i A‖^2,fun _ => sq_nonneg _,?_,?_⟩
    · simpa using (cost A sub).trans (mul_le_mul_of_nonneg_left (mass_mono sub) p)
    · intro i j h
      rw [pow_zero] at h
      simp [show j=0 by omega,A]
  | succ d ih =>
    let P := S.filter (fun z => z.im ≤ b (2^d-1))
    let Q := S \ P
    have ps : P ⊆ S := filter_subset ..
    have qs : Q ⊆ S := sdiff_subset
    have m : mass Q+mass P = mass S := Finset.sum_sdiff ps
    obtain ⟨F,f,r,v⟩ := ih P (fun A h => cost A (h.trans ps)) b mon
    obtain ⟨G,g,s,w⟩ := ih Q (fun A h => cost A (h.trans qs)) (fun j => b (2^d+j))
      (fun _ _ h => mon (Nat.add_le_add_left h _))
    refine ⟨fun i => F i+G i+‖total N i P‖^2,fun i =>
      add_nonneg (add_nonneg (f i) (g i)) (sq_nonneg _),?_,?_⟩
    · rw [sum_add_distrib,sum_add_distrib]
      push_cast
      linarith only [r,s,cost P ps,mul_le_mul_of_nonneg_left (mass_mono ps) p,
        congrArg (fun x : ℝ => (d+1:ℝ)*K*x) m]
    intro i j h
    push_cast
    have k : 0 < (d+1:ℝ) := by positivity
    rw [pow_succ] at h
    by_cases l : j < 2^d
    · have eq : S.filter (fun z => z.im ≤ b j) = P.filter (fun z => z.im ≤ b j) := by
        ext z
        simp only [P,mem_filter]
        exact ⟨fun t => ⟨⟨t.1,t.2.trans (mon (by omega))⟩,t.2⟩,fun t => ⟨t.1.1,t.2⟩⟩
      rw [eq]
      exact (v i j l).trans (mul_le_mul (by linarith)
        (by linarith [g i,sq_nonneg (‖total N i P‖)]) (f i) (by positivity))
    · let A := S.filter (fun z => z.im ≤ b j)
      have u : P ⊆ A := by
        intro z hz
        obtain ⟨t,a⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨t,a.trans (mon (by omega))⟩
      have eq : Q.filter (fun z => z.im ≤ b j) = A \ P := by
        ext z
        constructor
        · intro zq
          obtain ⟨t,a⟩ := mem_filter.mp zq
          obtain ⟨e,i'⟩ := mem_sdiff.mp t
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨e,a⟩,i'⟩
        · intro za
          obtain ⟨t,a⟩ := mem_sdiff.mp za
          obtain ⟨e,i'⟩ := mem_filter.mp t
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨e,a⟩,i'⟩
      have r' := w i (j-2^d) (by omega)
      rw [Nat.add_sub_of_le (by omega : 2^d ≤ j),eq] at r'
      have t : total N i A = total N i P + total N i (A \ P) := by
        rw [add_comm]
        exact (Finset.sum_sdiff u).symm
      change ‖total N i A‖^2 ≤ _
      rw [t]
      apply (join_blocks k r').trans
      exact mul_le_mul_of_nonneg_left (by linarith [f i]) (by positivity)

#print axioms maximal_grid
end LocalLegendre.SplitLine
