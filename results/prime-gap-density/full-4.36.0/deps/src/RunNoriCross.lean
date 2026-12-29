import RunNoriIntervals

/-! The distance between intervals controls the archimedean term. -/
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

theorem pole (a : φ.rOut+ψ.rOut ≤ h) (v : exp h ≤ G)
    {z : ℂ} (q : ‖z‖ ≤ 1/2) : ‖transform (translate (kernel φ ψ) (-h)) z‖ ≤ G := by
  let k := translate (kernel φ ψ) (-h)
  have l : L1 k = 1 := by rw [L1_shift,RunTulsi.mass]
  change ‖∫ u : ℝ, k u * Complex.exp (Complex.I*z*u)‖ ≤ G
  refine (norm_integral_le_integral_norm _).trans ?_
  have e : (∫ u : ℝ, ‖k u‖*G) = G := by rw [integral_mul_const,← L1,l,one_mul]
  rw [← e]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((((smooth_test φ ψ).shift (-h)).integ.norm).mul_const G) (Eventually.of_forall fun u => ?_)
  by_cases n : k u = 0
  · simp [n]
  have y : |u + -h| < h := (lt_of_not_ge fun j => n (endpt φ ψ j)).trans_le a
  obtain ⟨y₁,y₂⟩ := abs_lt.mp y
  dsimp only
  rw [norm_mul,Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left ((exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)).trans v)
    (norm_nonneg _)
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right q (abs_nonneg _)).trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ u)]
  linarith

theorem cross_bound (a : φ.rOut+ψ.rOut ≤ h) (v : exp h ≤ G) :
    readout (kernel φ ψ) h ≤ 2*G := by
  have t : RightSided (translate (kernel φ ψ) (-h)) := by
    intro u i
    exact endpt φ ψ (le_trans (by linarith : φ.rOut+ψ.rOut ≤ -(u + -h)) (neg_le_abs _))
  refine (poles_only ((smooth_test φ ψ).shift _) t (fun _ => kernel_nonneg φ ψ _)).trans ?_
  linarith only [pole φ ψ a v (by norm_num : ‖Complex.I/2‖ ≤ 1/2),
    pole φ ψ a v (by norm_num : ‖-Complex.I/2‖ ≤ 1/2)]


theorem ascending (g : shell X G q S) (u : 0 < G) (f : ∀ i ∈ S, (F i).rOut ≤ rad i (q i))
    (l : i ∈ S) (v : j ∈ S) (r : i < j) :
    readout (kernel (F j) (F i)) (mid j (q j) - mid i (q i)) ≤ 2*G := by
  obtain ⟨p,z,_,h⟩ := g.1 i l
  obtain ⟨y,w,c,_⟩ := g.1 j v
  obtain ⟨_,_,a,b⟩ := near p z
  obtain ⟨_,_,d,e⟩ := near y w
  have n := log_le_log (Nat.cast_pos.mpr (p.trans z)) (Nat.cast_le.mpr (g.2 i l j v r))
  apply cross_bound
  · linarith only [f i l,f j v,b,d,n]
  have m := log_le_log (Nat.cast_pos.mpr (y.trans w)) ((Nat.cast_le.mpr c).trans h)
  rw [log_mul u.ne' (Nat.cast_pos.mpr p).ne'] at m
  apply (le_log_iff_exp_le u).mp
  linarith only [m,a,e,(F i).rOut_pos,f i l,(F j).rOut_pos,f j v]

theorem pair_estimate (hr : RealWeil) (g : shell X G q S) (u : 0 < G)
    (f : ∀ i ∈ S, (F i).rOut ≤ rad i (q i))
    (i) (l : i ∈ S) (j) (v : j ∈ S) (r : i ≠ j) :
    readout (kernel (F i) (F j)) (mid i (q i) - mid j (q j)) ≤ 2*G := by
  rcases lt_or_gt_of_ne r with a|a
  · rw [← neg_sub (mid j (q j)),RunTulsi.swap _ _ hr]
    exact ascending F g u f l v a
  exact ascending F g u f v l a

#print axioms pole
#print axioms cross_bound
#print axioms ascending
#print axioms pair_estimate
end LocalLegendre.RunNori
