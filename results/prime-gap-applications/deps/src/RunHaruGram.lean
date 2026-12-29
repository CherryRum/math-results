import RunHaruSum
noncomputable section
namespace LocalLegendre.RunHaru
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

theorem negative (hr : RealWeil) (base : readout (kernel φ φ) 0 ≤ T*D)
    (diag : ∀ i ∈ S, readout (kernel (F i) (F i)) 0 ≤ L i*D) (pd : 0 < D) (pe : 0 ≤ E)
    (off : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → readout (kernel (F i) (F j)) (x i-x j) ≤ E)
    (pv : ∀ i ∈ S, 0 < L i) (nv : (∑ i ∈ S, 1/L i) ≤ 1)
    (v : ∀ i ∈ S, 0 ≤ w i) (u : ∀ i ∈ S, w i ≤ -readout (kernel (F i) φ) (x i)) :
    (∑ i ∈ S, (w i)^2/L i) ≤ T*D*(D+E) := by
  let b (i : ℕ) := w i/L i
  let y := D+E
  have p : 0 < y := by unfold y;positivity
  have vb : ∀ i ∈ S, 0 ≤ b i := fun i h => div_nonneg (v i h) (pv i h).le
  have z : ∑ i ∈ S, (w i)^2/L i ≤ ∑ i ∈ S, b i*(-readout (kernel (F i) φ) (x i)) := by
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
  simp only [mul_neg,sum_neg_distrib] at z
  have o := gram φ F hr S b x (-y)
  have l : 2*y*(∑ i ∈ S, w i^2/L i) ≤ y^2*(T*D)+y*(∑ i ∈ S, w i^2/L i) := by
    have h := mul_le_mul_of_nonneg_left base (sq_nonneg y)
    linarith only [o,h,d,mul_le_mul_of_nonneg_left z p.le]
  change _ ≤ T*D*y
  apply le_of_mul_le_mul_left _ p
  linarith only [l]



theorem forward4 (a : φ.rOut ≤ 2/(r:ℝ)) (b : ψ.rOut ≤ 2/(s:ℝ))
    (i : 0 < r) (j : r+4 ≤ s) (u : s+1 ≤ 2*r) :
    readout (kernel ψ φ) (spot 1 s - spot 1 r) ≤ 8 := by
  have v : 0 < s := by omega
  have d : 0 < (r:ℝ) := by exact_mod_cast i
  apply RunTulsi.cross_bound
  · have y := log_step i (by omega : r ≤ s) (by omega : s ≤ 2*r)
    have z := log_step (by omega : 0 < r+1) (by omega : r+1 ≤ s+1) u
    have h : (r:ℝ)+4 ≤ s := by exact_mod_cast j
    have k : 2/(s:ℝ) ≤ 2/r := div_le_div_of_nonneg_left (by norm_num) d (by linarith)
    unfold spot
    refine (add_le_add (b.trans k) a).trans ?_
    rw [← add_div,div_le_iff₀ d]
    push_cast at y z ⊢
    linarith only [y,z,h]
  have e := log_le_log (Nat.cast_pos.mpr (by omega : 0 < s+1)) (Nat.cast_le.mpr u)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) d.ne'] at e
  have m := log_le_log (Nat.cast_pos.mpr v) (Nat.cast_le.mpr (Nat.le_add_right s 1))
  have n := log_le_log d (Nat.cast_le.mpr (Nat.le_add_right r 1))
  rw [← exp_log (by norm_num : (0:ℝ) < 4),exp_le_exp,
    show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  unfold spot
  linarith only [e,m,n]

#print axioms negative
#print axioms forward4
end LocalLegendre.RunHaru
