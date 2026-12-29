import RunTulsiGram

/-! Bessel's inequality with unequal diagonal and a one-sided bound off the diagonal. -/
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

theorem weighted (pv : ∀ i ∈ S, 0 < L i) (nv : (∑ i ∈ S, 1/L i) ≤ 1) (b : ℕ → ℝ) :
    (∑ i ∈ S, b i)^2 ≤ ∑ i ∈ S, L i*b i^2 := by
  let z := ∑ i ∈ S, b i
  have h (i) (k : i ∈ S) : 2*z*b i ≤ L i*b i^2 + z^2*(1/L i) := by
    apply le_of_mul_le_mul_left _ (pv i k)
    rw [mul_add,← mul_assoc,show L i*(z^2*(1/L i)) = z^2 by have := pv i k;field_simp]
    linarith only [sq_nonneg (L i*b i-z)]
  have g := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,← mul_sum] at g
  change 2*z*z ≤ _ at g
  change z^2 ≤ _
  linarith only [g,mul_le_mul_of_nonneg_left nv (sq_nonneg z)]

theorem gram_upper (diag : ∀ i ∈ S, readout (kernel (F i) (F i)) 0 ≤ L i * D) (pe : 0 ≤ E)
    (off : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → readout (kernel (F i) (F j)) (x i-x j) ≤ E)
    (v : ∀ i ∈ S, 0 ≤ b i) (pv : ∀ i ∈ S, 0 < L i) (nv : (∑ i ∈ S, 1/L i) ≤ 1) :
    ∑ i ∈ S, b i * ∑ j ∈ S, b j * readout (kernel (F i) (F j)) (x i-x j) ≤
      (D+E)*∑ i ∈ S, L i*b i^2 := by
  have g : ∀ i ∈ S, ∑ j ∈ S, b j * readout (kernel (F i) (F j)) (x i-x j) ≤
      (L i*D)*b i+E*∑ j ∈ S, b j := by
    intro i h
    have f (j) (k : j ∈ S) :
        b j * readout (kernel (F i) (F j)) (x i-x j) ≤
          (if i = j then (L i*D)*b i else 0)+E*b j := by
      split
      · subst j
        rw [sub_self]
        linarith only [mul_le_mul_of_nonneg_right (diag i h) (v i h),mul_nonneg pe (v i h)]
      next e =>
        rw [zero_add,mul_comm E]
        exact mul_le_mul_of_nonneg_left (off i h j k e) (v j k)
    simpa only [sum_add_distrib,sum_ite_eq,ite_eq_left h,← mul_sum] using sum_le_sum f
  refine (sum_le_sum (fun i j => mul_le_mul_of_nonneg_left (g i j) (v i j))).trans ?_
  simp only [mul_add,sum_add_distrib]
  rw [← sum_mul,show (∑ i ∈ S, b i*(L i*D*b i)) = D*∑ i ∈ S, L i*b i^2 from by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
  linarith only [mul_le_mul_of_nonneg_left (weighted pv nv b) pe]

theorem bessel (hr : RealWeil) (base : readout (kernel φ φ) 0 ≤ T*D)
    (diag : ∀ i ∈ S, readout (kernel (F i) (F i)) 0 ≤ L i*D) (pd : 0 < D) (pe : 0 ≤ E)
    (off : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → readout (kernel (F i) (F j)) (x i-x j) ≤ E)
    (pv : ∀ i ∈ S, 0 < L i) (nv : (∑ i ∈ S, 1/L i) ≤ 1)
    (v : ∀ i ∈ S, 0 ≤ w i) (u : ∀ i ∈ S, w i ≤ readout (kernel (F i) φ) (x i)) :
    (∑ i ∈ S, (w i)^2/L i) ≤ T*D*(D+E) := by
  let b (i : ℕ) := w i/L i
  let y := D+E
  have p : 0 < y := by unfold y;positivity
  have vb : ∀ i ∈ S, 0 ≤ b i := fun i h => div_nonneg (v i h) (pv i h).le
  have z : ∑ i ∈ S, (w i)^2/L i ≤ ∑ i ∈ S, b i*readout (kernel (F i) φ) (x i) := by
    apply sum_le_sum
    intro i h
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (u i h) (vb i h))
    unfold b
    ring
  have d := gram_upper F diag pe off vb pv nv
  rw [show (∑ i ∈ S, L i*b i^2) = (∑ i ∈ S, w i^2/L i) from by
    apply sum_congr rfl
    intro i h
    have q := pv i h
    unfold b
    field_simp] at d
  have l : 2*y*(∑ i ∈ S, w i^2/L i) ≤ y^2*(T*D)+y*(∑ i ∈ S, w i^2/L i) :=
    (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*y)).trans
      ((gram φ F hr S b x y).trans (add_le_add (mul_le_mul_of_nonneg_left base (sq_nonneg _)) d))
  change _ ≤ T*D*y
  apply le_of_mul_le_mul_left _ p
  linarith only [l]

#print axioms weighted
#print axioms gram_upper
#print axioms bessel
end LocalLegendre.RunTulsi
