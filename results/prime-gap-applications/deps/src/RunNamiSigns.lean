import RunNamiRadius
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

def val (φ : ContDiffBump (0:ℝ)) (x : ℕ → ℝ) (i : ℕ) := readout (kernel φ φ) (x i)

theorem signed (hr : RealWeil) (t : 0 < T) (d : 0 < D)
    (p : readout (kernel φ φ) 0 ≤ T*D) (g : (S.card:ℝ) ≤ T)
    (o : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → readout (kernel φ φ) (x i-x j) ≤ 16) :
    ∑ i ∈ S, (val φ x i)^2/T ≤ 2*(T*D*(D+16)) := by
  let P := S.filter fun i => 0 ≤ val φ x i
  let Q := S.filter fun i => ¬ 0 ≤ val φ x i
  have y {J : Finset ℕ} (a : J ⊆ S) : (∑ _i ∈ J, 1/T) ≤ 1 := by
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one t]
    exact (Nat.cast_le.mpr (card_le_card a)).trans g
  have z {J : Finset ℕ} (a : J ⊆ S) (i) (u : i ∈ J) (j) (v : j ∈ J) (h : i ≠ j) :=
    o i (a u) j (a v) h
  have A : P ⊆ S := filter_subset _ _
  have B : Q ⊆ S := filter_subset _ _
  have h := RunTulsi.bessel φ (fun _ => φ) (S:=P) (x:=x) (L:=fun _ => T)
    (w:=val φ x) hr p (fun _ _ => p) d (by norm_num : (0:ℝ) ≤ 16)
    (z A) (fun _ _ => t) (y A) (fun _ h => (mem_filter.mp h).2) (fun _ _ => le_rfl)
  have k := RunHaru.negative φ (fun _ => φ) (S:=Q) (x:=x) (L:=fun _ => T)
    (w:=fun i => -val φ x i) hr p (fun _ _ => p) d (by norm_num : (0:ℝ) ≤ 16)
    (z B) (fun _ _ => t) (y B)
    (fun _ h => neg_nonneg.mpr (lt_of_not_ge (mem_filter.mp h).2).le) (fun _ _ => le_rfl)
  simp only [neg_sq] at k
  rw [← sum_filter_add_sum_filter_not S (fun i => 0 ≤ val φ x i),two_mul]
  exact add_le_add h k

theorem separated (hr : RealWeil) (c : 4 ≤ N) (a : φ.rOut+φ.rOut ≤ pad N)
    (h : ∀ i ∈ S, N ≤ i ∧ i < 2*N ∧ localAt N i (x i) ∧ i%4 = j) :
    ∀ i ∈ S, ∀ r ∈ S, i ≠ r → readout (kernel φ φ) (x i-x r) ≤ 16 := by
  intro i e r f b
  obtain ⟨l,y,v,m⟩ := h i e
  obtain ⟨u,z,w,n⟩ := h r f
  rcases lt_or_gt_of_ne b with d|d
  · have q := apart c l (by omega) z v w
    rw [← neg_sub (x r),RunTulsi.swap _ _ hr]
    exact far_cross φ φ (a.trans q.1) q.2
  have q := apart c u (by omega) y w v
  exact far_cross φ φ (a.trans q.1) q.2

#print axioms signed
#print axioms separated
end LocalLegendre.RunNami
