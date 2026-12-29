import RunHokendakeLog
noncomputable section
namespace LocalLegendre.RunHokendake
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

open RunWarusawa (variance dev)

open RunHiziridake (Family moment rangeRow)


theorem mass (f : Family N w S A B) : (S.card:ℝ)≤4*(N:ℝ)^2 := by
  have g : S.image A⊆range ((2*N)^2) := by
    intro m h
    obtain ⟨i,k,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (mem_Ico.mp (f.band i k)).2
  have m := card_le_card g
  rw [card_image_of_injOn f.first,card_range] at m
  exact_mod_cast (show S.card≤4*N^2 by linarith only [m])

theorem one (f : Family N w S A B) (t : i∈S) :
    256*(diff (A i) (B i))^2≤257*(dev (A i).sqrt (A i) (B i))^2+65792 := by
  have y := (mem_Ico.mp (rangeRow f t)).1
  obtain ⟨l,j⟩ := f.width i t
  have := f.start
  have v : w≤N := by nlinarith [f.small]
  obtain ⟨a,b⟩ := move (r:=(A i).sqrt) (by omega) rfl l (by omega)
  have d := pow_le_pow_left₀ a b 2
  linarith only [d,sq_nonneg (256*diff (A i) (B i)-257*dev (A i).sqrt (A i) (B i))]

theorem budget (p : moment N) (f : Family N w S A B) :
    ∑i∈S,(diff (A i) (B i))^2≤129000000*(N:ℝ)^2*w := by
  have v := sum_le_sum (fun _ h => one f h)
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at v
  have j : (1:ℝ)≤ w := by exact_mod_cast f.pos
  linarith only [p _ _ _ _ f,v,mass f,sq_nonneg (N:ℝ),
    mul_le_mul_of_nonneg_left j (sq_nonneg (N:ℝ))]

#print axioms mass
#print axioms one
#print axioms budget
end LocalLegendre.RunHokendake
