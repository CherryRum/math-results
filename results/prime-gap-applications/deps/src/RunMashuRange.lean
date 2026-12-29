import RunMashuDyad
noncomputable section
namespace LocalLegendre.RunMashu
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

open RunHokendake (dyad diff)
open RunSaroma (discrepancy)
variable {F E h t : ℕ}


def full (n F K : ℕ) := ∀ M w : ℕ,n≤F*M → 32*M≤F*n → 0< w →
    (w:ℝ)≤K*(log n)^2 → windows n M (32*M) w 8060000000

theorem stack (b : ∀t,M≤ t → 2*t≤32*M → windows n t (2*t) w 260000000) :
    windows n M (32*M) w 8060000000 := by
  have l := b M le_rfl (by omega)
  have r := b (2*M) (by omega) (by omega)
  have s := b (2*(2*M)) (by omega) (by omega)
  have y := b (2*(2*(2*M))) (by omega) (by omega)
  have z := b (2*(2*(2*(2*M)))) (by omega) (by omega)
  have g := glue l (glue r (glue s (glue y z)))
  rw [show 2*(2*(2*(2*(2*M))))=32*M by omega] at g
  norm_num at g
  exact g

theorem cover (p : 0< n) (f : 0<F)
    (h : ∀ M : ℕ,n≤F*M → dyad M) (q : ∀w : ℕ,(w:ℝ)≤K*(log n)^2 →
      tame n F w ∧ F*w^4≤ n) : full n F K := by
  intro M w x y u s
  obtain ⟨a,b⟩ := q _ s
  refine stack (fun t i j => ?_)
  have r := x.trans (Nat.mul_le_mul_left F i)
  exact one p f a (h _ r) r (j.trans y) u (Nat.le_of_mul_le_mul_left (b.trans r) f)

theorem sufficient (p : 0< log n) (v : 2*log F≤ log n)
    (s : 4*K*(log F)^2≤(log n)^2)
    (q : (F:ℝ)*K^4*(log n)^8≤ n)
    (u : (w:ℝ)≤K*(log n)^2) : tame n F w ∧ F*w^4≤ n := by
  refine ⟨⟨p,v,?_⟩,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right s (sq_nonneg (log n)),
      mul_le_mul_of_nonneg_right u (sq_nonneg (log F))]
  have y : (F:ℝ)*w^4≤ n := by
    linarith only [q,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) u 4) (Nat.cast_nonneg (α:=ℝ) F)]
  exact_mod_cast y

#print axioms stack
#print axioms cover
#print axioms sufficient
end LocalLegendre.RunMashu
