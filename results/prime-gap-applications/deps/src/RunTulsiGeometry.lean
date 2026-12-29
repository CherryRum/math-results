import RunTulsiSign
import RunTulsiScale
import RunTulsiBessel

/-! Disjoint intervals in the dyadic range. Row lengths need not be constant. -/
noncomputable section
namespace LocalLegendre.RunTulsi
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

def pack (N : ℕ) (len : ℕ → ℕ) (S : Finset ℕ) :=
  (∀ r ∈ S, N ≤ r ∧ 0 < len r ∧ r+len r ≤ 2*N) ∧
  (∀ r ∈ S, ∀ s ∈ S, r < s → r+len r ≤ s)

def radius (len : ℕ → ℕ) (i : ℕ) := (len i:ℝ)/(i+len i:ℕ)

theorem lengths (g : pack N len S) : ∑ i ∈ S, len i ≤ N := by
  let A (i : ℕ) := Ico i (i+len i)
  have h : (S:Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj n
    apply disjoint_left.mpr
    intro r x y
    obtain ⟨a,b⟩ := mem_Ico.mp x
    obtain ⟨c,d⟩ := mem_Ico.mp y
    rcases lt_or_gt_of_ne n with l|l
    · exact (b.trans_le (g.2 i hi j hj l)).not_ge c
    · exact (d.trans_le (g.2 j hj i hi l)).not_ge a
  have e : S.biUnion A ⊆ Ico N (2*N) := by
    intro r v
    obtain ⟨i,l,k⟩ := mem_biUnion.mp v
    obtain ⟨a,b⟩ := mem_Ico.mp k
    exact mem_Ico.mpr ⟨(g.1 i l).1.trans a,b.trans_le (g.1 i l).2.2⟩
  have w := card_le_card e
  rw [card_biUnion h,Nat.card_Ico,show 2*N-N=N by omega] at w
  simpa [A] using w

theorem sum_radius (p : 0 < N) (g : pack N len S)
    (a : ∀ i ∈ S, 1/L i ≤ radius len i) : ∑ i ∈ S, 1/L i ≤ 1 := by
  have y : 0 < (N:ℝ) := by exact_mod_cast p
  have v (i) (j : i ∈ S) : 1/L i ≤ (len i:ℝ)/N :=
    (a i j).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) y
      (Nat.cast_le.mpr ((g.1 i j).1.trans (Nat.le_add_right i (len i)))))
  refine (sum_le_sum v).trans ?_
  rw [← sum_div,div_le_iff₀ y,one_mul,← Nat.cast_sum]
  exact Nat.cast_le.mpr (lengths g)

theorem off (hr : RealWeil) (_p : 0 < N) (g : pack N len S)
    (a : ∀ i ∈ S, (F i).rOut ≤ radius len i) (r) (l : r ∈ S) (s) (k : s ∈ S) (n : r ≠ s) :
    readout (kernel (F r) (F s)) (spot (len r) r-spot (len s) s) ≤ 8 := by
  obtain ⟨u,_,v⟩ := g.1 r l
  obtain ⟨w,_,z⟩ := g.1 s k
  rcases lt_or_gt_of_ne n with y|y
  · rw [← neg_sub (spot (len s) s),swap _ _ hr]
    exact forward _ _ (a r l) (a s k) (by omega) (g.2 r l s k y) (by omega)
  exact forward _ _ (a s k) (a r l) (by omega) (g.2 s k r l y) (by omega)

theorem family (hr : RealWeil) (o : φ.rOut = 1) (p : 0 < N) (g : pack N len S)
    (d : ∀ U : ℝ, 1 ≤ U → U ≤ 6*N →
      readout (kernel (shrink φ U) (shrink φ U)) 0 ≤ U*D) (pd : 0 < D)
    (t : 1 ≤ T) (t' : T ≤ 6*N)
    (bounds : ∀ i ∈ S, 1 ≤ L i ∧ L i ≤ 6*N ∧ 1/L i ≤ radius len i)
    (v : ∀ i ∈ S, 0 ≤ w i)
    (u : ∀ i ∈ S, w i ≤ readout (kernel (shrink φ (L i)) (shrink φ T)) (spot (len i) i)) :
    (∑ i ∈ S, (w i)^2/L i) ≤ T*D*(D+8) := by
  have a (i) (j : i ∈ S) : 0 < L i := zero_lt_one.trans_le (bounds i j).1
  have e (i) (j : i ∈ S) : (shrink φ (L i)).rOut ≤ radius len i := by
    rw [outside φ (a i j),o];exact (bounds i j).2.2
  exact bessel (shrink φ T) (fun i => shrink φ (L i)) (x:=fun i => spot (len i) i) hr (d T t t')
    (fun i j => d _ (bounds i j).1 (bounds i j).2.1) pd (by norm_num)
    (off _ hr p g e) a (sum_radius p g (fun i j => (bounds i j).2.2)) v u

#print axioms lengths
#print axioms sum_radius
#print axioms off
#print axioms family
end LocalLegendre.RunTulsi
