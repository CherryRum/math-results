import RunAkanMove
noncomputable section
namespace LocalLegendre.RunAkan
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

open RunMashu (full windows)


theorem expanded (g : windows n M (32*M) w 8060000000)
    (a : apart S A h) (b : apart S B h)
    (u : ∀i∈S,M≤A i ∧ A i+h≤32*M ∧ A i≤B i ∧ B i≤A i+w) :
    (copies S h).card≤32*M ∧
    ∑i∈copies S h,(discrepancy n (shift A i) (shift B i))^2≤8060000000*M*w*(log n)^2 := by
  have e (i) (k : i∈copies S h) :
      M≤ shift A i ∧ shift A i<32*M ∧ shift A i≤ shift B i ∧ shift B i≤ shift A i+w := by
    obtain ⟨j,t⟩ := parts k
    obtain ⟨l,r,p,q⟩ := u _ j
    unfold shift
    omega
  have v : (copies S h).image (shift A)⊆range (32*M) := by
    intro k t
    obtain ⟨i,j,rfl⟩ := mem_image.mp t
    exact mem_range.mpr (e i j).2.1
  have m := card_le_card v
  rw [card_image_of_injOn (injection a),card_range] at m
  exact ⟨m,g _ _ _ (injection a) (injection b) (fun i k =>
    ⟨(e i k).1,(e i k).2.1.le,(e i k).2.2⟩)⟩

theorem saving (g : windows n M (32*M) w 8060000000)
    (a : apart S A h) (b : apart S B h) (q : h^2≤ w)
    (u : ∀i∈S,M≤A i ∧ A i+h≤32*M ∧ A i≤B i ∧ B i≤A i+w) :
    h*∑i∈S,(discrepancy n (A i) (B i))^2≤17000000000*M*w*(log n)^2 := by
  obtain ⟨t,v⟩ := expanded g a b u
  have j (i) (k : i∈copies S h) :
      (discrepancy n (A i.unpair.1) (B i.unpair.1))^2≤
        2*(discrepancy n (shift A i) (shift B i))^2+2*w*(log n)^2 :=
    point (u _ (parts k).1).2.2.1 (parts k).2.le q
  have r := sum_le_sum j
  rw [give S h (fun i => (discrepancy n (A i) (B i))^2),sum_add_distrib,←mul_sum,
    sum_const,nsmul_eq_mul] at r
  have m : ((copies S h).card:ℝ)≤32*M := by exact_mod_cast t
  linarith only [r,v,mul_le_mul_of_nonneg_right m (by positivity : 0≤(w:ℝ)*(log n)^2),
    show 0≤(M:ℝ)*w*(log n)^2 by positivity]

#print axioms expanded
#print axioms saving
end LocalLegendre.RunAkan
