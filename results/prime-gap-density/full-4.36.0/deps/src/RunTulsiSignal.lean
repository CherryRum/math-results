import RunTulsiPhysical
import RunTulsiScale

/-! Use the smaller of the two peaks to control the prime-power term. -/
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
variable {C : ℝ}

theorem permute (hr : RealWeil) (h : ℝ) :
    readout (kernel φ ψ) h = readout (kernel ψ φ) h := by
  apply (cosines φ ψ hr h).unique
  simpa only [mul_comm (ampAt φ _) (ampAt ψ _)] using cosines ψ φ hr h

theorem read_min (hr : RealWeil) (o : φ.rOut = 1) (b : 1/φ.rIn = B)
    (p : 0 < T) (q : 0 < U) (i : 0 < r) (u : 0 < H)
    (f : 1/U+1/T ≤ (H:ℝ)/(r+H:ℕ)) (j : 1 ≤ 2*log r) :
    (r:ℝ)-2 - B/2*min T U*(∑ n ∈ Ioo (r^2) ((r+H)^2), wt n) ≤
      readout (kernel (shrink φ U) (shrink φ T)) (spot H r) := by
  have z (V : ℝ) (k : 0 < V) : B/2*V = 1/(2*(shrink φ V).rIn) := by
    rw [inside φ k,← b]
    have y := φ.rIn_pos
    field_simp
  rcases le_total T U with a|a
  · rw [min_eq_left a,z T p]
    exact detect _ _ i u (by rwa [outside φ p,outside φ q,o]) j
  rw [min_eq_right a,z U q,permute _ _ hr]
  exact detect _ _ i u (by rwa [outside φ p,outside φ q,o,add_comm]) j

theorem width_product (p : 0 < T) (q : 0 < U)
    (f : 1/U+1/T = (H:ℝ)/(r+H:ℕ)) (v : H ≤ r) (i : 0 < r) :
    min T U*H ≤ 4*(r:ℝ) := by
  have y : 0 < ((r+H:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < r+H)
  have m : min T U*(1/U+1/T) ≤ 2 := by
    rw [mul_add,mul_one_div,mul_one_div]
    linarith only [(div_le_one q).mpr (min_le_right T U),(div_le_one p).mpr (min_le_left T U)]
  rw [f,← mul_div_assoc,div_le_iff₀ y,Nat.cast_add] at m
  linarith only [m,(Nat.cast_le (α:=ℝ)).mpr v]

def offer (N r H : ℕ) (T U ε : ℝ) :=
  (1-ε)*r-(1+ε)/2*min T U*((primes r H).card * (2*log (2*N:ℕ)/r))

theorem signal (hr : RealWeil) (o : φ.rOut = 1) (b : 1/φ.rIn = 1+ε)
    (g : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r H : ℕ, N ≤ r → 0 < H → r+H ≤ 2*N →
      ∀ T U : ℝ, 0 < T → 0 < U → 1/U+1/T = (H:ℝ)/(r+H:ℕ) →
      offer N r H T U ε ≤ readout (kernel (shrink φ U) (shrink φ T)) (spot H r) := by
  let δ := ε/(4*(1+ε))
  have y : 0 < δ := by unfold δ;positivity
  have l : δ*(4*(1+ε)) = ε := div_mul_cancel₀ _ (by positivity)
  have z := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨R,w⟩ := eventually_atTop.mp ((powers y).and
    ((tendsto_log_atTop.comp z).eventually_ge_atTop (1/2)))
  filter_upwards [eventually_ge_atTop R,eventually_gt_atTop 0,z.eventually_ge_atTop (4/ε)]
    with N n a e r H k u v T U p q f
  have i := a.trans_le k
  obtain ⟨w₁,w₂⟩ := w r (n.trans k)
  change 1/2 ≤ log r at w₂
  have d := read_min φ hr o b p q i u f.le (by linarith)
  have c := mul_le_mul_of_nonneg_left (RunClove.cost (w₁ H) i v)
    (show 0 ≤ (1+ε)/2*min T U by positivity)
  have m : (1+ε)/2*min T U*(H*δ) ≤ ε/2*r := by
    linarith only [mul_le_mul_of_nonneg_right (width_product p q f (by omega) i)
      (show 0 ≤ (1+ε)*δ by positivity),congrArg (· * (r:ℝ)) l]
  have j := (div_le_iff₀ g).mp (e.trans (Nat.cast_le.mpr k))
  unfold offer
  linarith only [d,c,m,j]

#print axioms permute
#print axioms read_min
#print axioms width_product
#print axioms signal
end LocalLegendre.RunTulsi
