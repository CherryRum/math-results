import RunNoriCross

/-! A fixed multiplicative range may span an arbitrary number of octaves.
The extra contribution to the diagonal bound is independent of the number of gaps. -/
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

theorem frame (hr : RealWeil) (o : φ.rOut = 1) (p : 0 < X) (u : 0 < G) (g : shell X G q S)
    (d : ∀ U : ℝ, 1 ≤ U → U ≤ Y →
      readout (kernel (shrink φ U) (shrink φ U)) 0 ≤ U*D) (pd : 0 < D)
    (t : 1 ≤ T) (t' : T ≤ Y)
    (bounds : ∀ i ∈ S, 1 ≤ L i ∧ L i ≤ Y ∧ 1/L i ≤ rad i (q i))
    (v : ∀ i ∈ S, 0 ≤ w i)
    (z : ∀ i ∈ S, w i ≤ readout (kernel (shrink φ (L i)) (shrink φ T)) (mid i (q i))) :
    (∑ i ∈ S, (w i)^2/L i) ≤ T*D*(D+2*G^2) := by
  have a (i) (j : i ∈ S) : 0 < L i := zero_lt_one.trans_le (bounds i j).1
  have e (i) (j : i ∈ S) : (shrink φ (L i)).rOut ≤ rad i (q i) := by
    rw [outside φ (a i j),o];exact (bounds i j).2.2
  have h : (∑ i ∈ S, 1/(L i*G)) ≤ 1 := by
    simp only [div_mul_eq_div_div,← sum_div]
    rw [div_le_iff₀ u,one_mul]
    exact (sum_le_sum (fun i j => (bounds i j).2.2)).trans (volume_bound p u g)
  have b (i) (j : i ∈ S) : readout (kernel (shrink φ (L i)) (shrink φ (L i))) 0 ≤ L i*G*(D/G) :=
    (d _ (bounds i j).1 (bounds i j).2.1).trans_eq (by field_simp)
  have base : readout (kernel (shrink φ T) (shrink φ T)) 0 ≤ T*G*(D/G) :=
    (d T t t').trans_eq (by field_simp)
  have f := RunTulsi.bessel (shrink φ T) (fun i => shrink φ (L i)) (x:=fun i => mid i (q i))
    hr base b (div_pos pd u) (by positivity : 0 ≤ 2*G) (pair_estimate _ hr g u e)
    (fun i j => mul_pos (a i j) u) h v z
  simp only [div_mul_eq_div_div,← sum_div] at f
  exact ((div_le_iff₀ u).mp f).trans_eq (by field_simp)

#print axioms frame
end LocalLegendre.RunNori
