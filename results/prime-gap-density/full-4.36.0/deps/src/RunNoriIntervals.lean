import RunTulsiSignal
import RunTulsiSign
import RunTulsiBessel

/-! An interval is specified by its two integer endpoints, neither assumed to be a square. -/
noncomputable section
namespace LocalLegendre.RunNori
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
open RunClove RunThyme
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}
variable (F : ℕ → ContDiffBump (0:ℝ))
variable {L w : ℕ → ℝ}
variable {len : ℕ → ℕ}
variable {C : ℝ}
open RunTulsi
variable {P Q X i j : ℕ} {q : ℕ → ℕ} {A R Y : ℝ}

def rad (P Q : ℕ) := ((Q:ℝ)-P)/(2*Q)
def mid (P Q : ℕ) := (log P+log Q)/2
def shell (X : ℕ) (G : ℝ) (q : ℕ → ℕ) (S : Finset ℕ) :=
  (∀ i ∈ S, 0 < i ∧ i < q i ∧ q i ≤ X ∧ (X:ℝ) ≤ G*i) ∧
  (∀ i ∈ S, ∀ j ∈ S, i < j → q i ≤ j)

theorem near (p : 0 < P) (v : P < Q) :
    0 < rad P Q ∧ rad P Q ≤ 1 ∧
    log P+rad P Q ≤ mid P Q ∧ mid P Q+rad P Q ≤ log Q := by
  have i : (0:ℝ) < P := by exact_mod_cast p
  have t : (P:ℝ) < Q := by exact_mod_cast v
  have r := i.trans t
  have h := log_step p v.le le_rfl
  have k : ((Q:ℝ)-P)/(2*Q) ≤ (log Q-log P)/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h]
  unfold rad mid
  refine ⟨div_pos (by linarith) (by positivity),(div_le_one (by positivity)).mpr (by linarith),?_,?_⟩ <;>
    linarith only [k]

theorem total_width (g : shell X G q S) : ∑ i ∈ S, (q i-i) ≤ X := by
  let A (i : ℕ) := Ico i (q i)
  have h : (S:Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj n
    apply disjoint_left.mpr
    intro r x y
    obtain ⟨a,b⟩ := mem_Ico.mp x
    obtain ⟨c,d⟩ := mem_Ico.mp y
    rcases lt_or_gt_of_ne n with l|l
    · exact (b.trans_le (g.2 i hi j hj l)).not_ge c
    · exact (d.trans_le (g.2 j hj i hi l)).not_ge a
  have e : S.biUnion A ⊆ range X := by
    intro r v
    obtain ⟨i,l,k⟩ := mem_biUnion.mp v
    exact mem_range.mpr ((mem_Ico.mp k).2.trans_le (g.1 i l).2.2.1)
  have w := card_le_card e
  rw [card_biUnion h,card_range] at w
  simpa [A] using w

theorem volume_bound (p : 0 < X) (v : 0 < G) (g : shell X G q S) :
    ∑ i ∈ S, rad i (q i) ≤ G := by
  have a : 0 < (X:ℝ) := by exact_mod_cast p
  have y (i) (j : i ∈ S) : rad i (q i) ≤ G/X*((q i-i:ℕ):ℝ) := by
    obtain ⟨z,b,_,c⟩ := g.1 i j
    have m : (i:ℝ) < q i := by exact_mod_cast b
    have l : (0:ℝ) < q i := by exact_mod_cast z.trans b
    have f : 1/(2*(q i:ℝ)) ≤ G/X := by
      rw [div_le_div_iff₀ (by positivity) a]
      linarith only [c,mul_lt_mul_of_pos_left m v,mul_pos v l]
    rw [rad,Nat.cast_sub b.le,div_eq_mul_one_div,mul_comm (_ - _)]
    exact mul_le_mul_of_nonneg_right f (sub_nonneg.mpr m.le)
  refine (sum_le_sum y).trans ?_
  rw [← mul_sum,← Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (total_width g)) (by positivity :
    0 ≤ G/X)).trans_eq (div_mul_cancel₀ _ a.ne')

#print axioms near
#print axioms total_width
#print axioms volume_bound
end LocalLegendre.RunNori
