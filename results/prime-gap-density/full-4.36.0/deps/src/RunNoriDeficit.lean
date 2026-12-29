import RunNoriPhysical

/-! Common lower bound for the correlation, independent of the reference width. -/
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

def atomsIn (P Q : ℕ) := ∑ n ∈ Ioo P Q, wt n
def deficit (P Q : ℕ) := √P - 2 - 2/rad P Q * atomsIn P Q
def weight (P Q : ℕ) := max (deficit P Q) 0

theorem read_min (hr : RealWeil) (o : φ.rOut = 1) (b : 1/φ.rIn = B)
    (p : 0 < T) (q : 0 < U) (i : 0 < P) (u : P < Q)
    (f : 1/U+1/T ≤ rad P Q) (j : 1 ≤ log P) :
    (√P)-2 - B/2*min T U*(∑ n ∈ Ioo P Q, wt n) ≤
      readout (kernel (shrink φ U) (shrink φ T)) (mid P Q) := by
  have z (V : ℝ) (k : 0 < V) : B/2*V = 1/(2*(shrink φ V).rIn) := by
    rw [inside φ k,← b]
    have y := φ.rIn_pos
    field_simp
  rcases le_total T U with a|a
  · rw [min_eq_left a,z T p]
    exact detect _ _ i u (by rwa [outside φ p,outside φ q,o]) j
  rw [min_eq_right a,z U q,RunTulsi.permute _ _ hr]
  exact detect _ _ i u (by rwa [outside φ p,outside φ q,o,add_comm]) j


theorem amplitude_bound (p : 0 < T) (q : 0 < U)
    (f : 1/U+1/T = rad P Q) (y : B ≤ 2) :
    B/2*min T U ≤ 2/rad P Q := by
  have m : min T U*(1/U+1/T) ≤ 2 := by
    rw [mul_add,mul_one_div,mul_one_div]
    linarith only [(div_le_one q).mpr (min_le_right T U),(div_le_one p).mpr (min_le_left T U)]
  have v : 0 < rad P Q := by rw [← f];positivity
  refine le_trans ?_ ((le_div_iff₀ v).mpr (by rwa [← f] : min T U * rad P Q ≤ 2))
  exact mul_le_of_le_one_left (by positivity) (by linarith)

theorem signal (hr : RealWeil) (o : φ.rOut = 1) (b : 1/φ.rIn = B)
    (y : B ≤ 2) (p : 0 < T) (q : 0 < U) (i : 0 < P) (u : P < Q)
    (f : 1/U+1/T = rad P Q) (j : 1 ≤ log P) :
    deficit P Q ≤ readout (kernel (shrink φ U) (shrink φ T)) (mid P Q) := by
  unfold deficit atomsIn
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (amplitude_bound p q f y)
    (sum_nonneg fun _ _ => wt_nonneg _)) _) (read_min φ hr o b p q i u f.le j)

#print axioms read_min
#print axioms amplitude_bound
#print axioms signal
end LocalLegendre.RunNori
