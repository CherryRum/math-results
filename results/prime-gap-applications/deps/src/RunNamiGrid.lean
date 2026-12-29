import RunNamiSigns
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

theorem group (hr : RealWeil) (c : 4 ≤ N) (t : 4*(N:ℝ) ≤ T) (d : 0 < D)
    (p : readout (kernel φ φ) 0 ≤ T*D) (a : φ.rOut+φ.rOut ≤ pad N)
    (l : ∀ i ∈ Ico N (2*N), localAt N i (x i)) (j : ℕ) :
    ∑ i ∈ (Ico N (2*N)).filter (fun i => i%4 = j), (val φ x i)^2/T ≤ 2*(T*D*(D+16)) := by
  have q : 0 < N := by omega
  refine signed φ hr (lt_of_lt_of_le (by positivity) t) d p ?_
    (separated φ (x:=x) (j:=j) hr c a ?_)
  · have y := card_filter_le (Ico N (2*N)) (fun i => i%4 = j)
    rw [Nat.card_Ico,show 2*N-N=N by omega] at y
    exact (Nat.cast_le.mpr y).trans (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  intro i e
  obtain ⟨h,z⟩ := mem_filter.mp e
  exact ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2,l i h,z⟩

theorem grid (hr : RealWeil) (c : 4 ≤ N) (t : 4*(N:ℝ) ≤ T) (d : 0 < D)
    (p : readout (kernel φ φ) 0 ≤ T*D) (a : φ.rOut+φ.rOut ≤ pad N)
    (l : ∀ i ∈ Ico N (2*N), localAt N i (x i)) :
    ∑ i ∈ Ico N (2*N), (2/T*val φ x i)^2 ≤ 32*D*(D+16) := by
  have y := sum_le_sum (s:=range 4) fun j _ => group φ hr c t d p a l j
  simp only [sum_filter,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at y
  rw [sum_comm] at y
  simp only [sum_ite_eq,mem_range,show ∀ i : ℕ, i%4 < 4 from fun _ => by omega,ite_true] at y
  have q : 0 < N := by omega
  have g : 0 < T := lt_of_lt_of_le (by positivity) t
  rw [show (∑ i ∈ Ico N (2*N), (2/T*val φ x i)^2) =
      4/T*∑ i ∈ Ico N (2*N), (val φ x i)^2/T by
    rw [mul_sum];exact sum_congr rfl fun _ _ => by ring]
  refine (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 4/T)).trans ?_
  exact le_of_eq (by field_simp;ring)

#print axioms group
#print axioms grid
end LocalLegendre.RunNami
