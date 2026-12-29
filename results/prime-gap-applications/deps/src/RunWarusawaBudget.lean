import RunWarusawaPrime
noncomputable section
namespace LocalLegendre.RunWarusawa
open Finset Filter Real MeasureTheory
open PrimeGaps (RealWeil)
open scoped ContDiff ComplexConjugate Real ArithmeticFunction
open RunNami
open PrimeGaps.Wings (wt wt_nonneg)
open RunClove RunThyme
open RunTulsi (kernel)
variable {J K U V s : ℕ} {Y α u v : ℝ} {S : Finset ℕ} {x : ℕ → ℝ}
open scoped Classical Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {N n m p q r M D d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C δ κ ρ θ : ℝ}


variable {R A B : ℕ → ℕ}
open RunKitadake (Around)

open RunAinodake (Size fit bounds Place Spaced rad scale step)
open RunTulsi (shrink swap)

variable {w : ℕ}

open RunShiomidake (Panel)

open RunArakawadake (rest residual)


theorem triple (p : X≤H+L+C) (y : 0≤X) : X^2≤3*H^2+3*L^2+3*C^2 := by
  linarith only [pow_le_pow_left₀ y p 2,sq_nonneg (H-L),sq_nonneg (L-C),sq_nonneg (C-H)]

theorem cardinal (f : Panel N w S R A B) : (S.card:ℝ)≤4*(N:ℝ)^2 := by
  have j : S.image A⊆range ((2*N)^2) := by
    intro m u
    obtain ⟨i,h,rfl⟩ := mem_image.mp u
    exact mem_range.mpr (RunAinodake.extent (f.rows i h) (RunShiomidake.endpoints f h).1).1
  have t := card_le_card j
  rw [card_image_of_injOn f.first,card_range] at t
  exact_mod_cast (show S.card≤4*N^2 by linarith only [t])

theorem combine (f : Panel N w S R A B)
    (p : ∑i∈S,(weighted (R i) (A i) (B i))^2≤42393600*w*(log N)^2)
    (q : ∑i∈S,(rest (A i) (B i))^2≤ w*(log N)^2) :
    ∑i∈S,(dev (R i) (A i) (B i))^2≤128000000*(N:ℝ)^2*w := by
  have z : 0< log N := log_pos (by have := f.start;exact_mod_cast (show 1<N by omega))
  have j (i) (l : i∈S) :=
    triple (individual f.start (f.rows i l) (f.segments i l)) (by positivity)
  have t := sum_le_sum j
  simp only [mul_pow,sq_abs,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at t
  have u := mul_le_mul_of_nonneg_left p (sq_nonneg (N:ℝ))
  have v := mul_le_mul_of_nonneg_left q (sq_nonneg (N:ℝ))
  have h := mul_le_mul_of_nonneg_right (cardinal f) (sq_nonneg (log N))
  have b := mul_le_mul_of_nonneg_right (show (1:ℝ)≤ w by exact_mod_cast f.pos)
    (show 0≤(N:ℝ)^2*(log N)^2 by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos z)
  linarith only [t,u,v,h,b,show 0≤(N:ℝ)^2*(log N)^2 by positivity]

#print axioms triple
#print axioms cardinal
#print axioms combine
end LocalLegendre.RunWarusawa
