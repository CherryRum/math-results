import RunMashuChange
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


def windows (n M t w : ℕ) (C : ℝ) := ∀ (S : Finset ℕ) (A B : ℕ → ℕ),
    Set.InjOn A S → Set.InjOn B S →
    (∀i∈S,M≤A i ∧ A i≤ t ∧ A i≤B i ∧ B i≤A i+w) →
    ∑i∈S,(discrepancy n (A i) (B i))^2≤C*M*w*(log n)^2

theorem one (p : 0< n) (f : 0<F) (g : tame n F w) (h : dyad M)
    (x : n≤F*M) (y : 2*M≤F*n) (u : 0< w) (v : w^4≤M) :
    windows n M (2*M) w 260000000 := by
  intro S A B l r e
  have j := h w S A B u v l r e
  have z (i) (k : i∈S) : (discrepancy n (A i) (B i))^2≤
      2*(log n)^2*(diff (A i) (B i))^2+2*w*(log n)^2 := by
    obtain ⟨a,b,c,d⟩ := e i k
    exact point g (near p f (x.trans (Nat.mul_le_mul_left F a)) (b.trans y)) c d
  have a := sum_le_sum z
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at a
  have s : S.image A⊆Iic (2*M) := by
    intro i k
    obtain ⟨m,b,rfl⟩ := mem_image.mp k
    exact mem_Iic.mpr (e m b).2.1
  have t := card_le_card s
  rw [card_image_of_injOn l,Nat.card_Iic] at t
  have m : M≠0 := by intro o;rw [o,mul_zero] at x;omega
  have b : (S.card:ℝ)≤3*M := by exact_mod_cast (show S.card≤3*M by omega)
  linarith only [a,mul_le_mul_of_nonneg_right j (sq_nonneg (log n)),
    mul_le_mul_of_nonneg_right b (by positivity : 0≤(w:ℝ)*(log n)^2),
    show 0≤(M:ℝ)*w*(log n)^2 by positivity]

theorem glue (u : windows n M (2*M) w 260000000)
    (v : windows n (2*M) t w C) :
    windows n M t w (260000000+2*C) := by
  intro S A B l r e
  let P := S.filter fun i => A i≤2*M
  let Q := S.filter fun i => ¬A i≤2*M
  have a : P⊆S := filter_subset _ _
  have b : Q⊆S := filter_subset _ _
  have x := u P A B (l.mono (by exact a)) (r.mono (by exact a))
    (fun i j => ⟨(e i (a j)).1,(mem_filter.mp j).2,(e i (a j)).2.2⟩)
  have y := v Q A B (l.mono (by exact b)) (r.mono (by exact b))
    (fun i j => ⟨le_of_not_ge (mem_filter.mp j).2,(e i (b j)).2⟩)
  rw [←sum_filter_add_sum_filter_not S (fun i => A i≤2*M)]
  exact (add_le_add x y).trans_eq (by push_cast;ring)

#print axioms one
#print axioms glue
end LocalLegendre.RunMashu
