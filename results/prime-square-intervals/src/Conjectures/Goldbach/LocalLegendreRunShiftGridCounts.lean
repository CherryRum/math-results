import Conjectures.Goldbach.LocalLegendreRunShiftGridGap
import Conjectures.Goldbach.LocalLegendreRunTandemRoom

/-! Uniform control of every product difference by the ordinary divisor estimate. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunShiftGrid
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

open RunTandem (Room slack)
variable {N : ℝ} {l r : ℕ}

theorem bounded {x : ℕ × ℕ} (p : 1 ≤ l) (s : x ∈ factors l r) :
    1 ≤ x.1 ∧ 1 ≤ prod x ∧ prod x ≤ r*r := by
  obtain ⟨a,b⟩ := mem_product.mp s
  obtain ⟨i,j⟩ := mem_Icc.mp a
  obtain ⟨k,t⟩ := mem_Icc.mp b
  exact ⟨p.trans i, Nat.mul_pos (p.trans i) (p.trans k),Nat.mul_le_mul j t⟩

theorem same (n : Room N) (p : 1 ≤ l) (v : (r:ℝ) ≤ N) (x : ℕ × ℕ) (b : ℕ) :
    ((allPairs l r).filter fun w => w.1 = x ∧ prod w.2 = b).card ≤ ⌊slack N⌋₊ := by
  let F := (allPairs l r).filter fun w => w.1 = x ∧ prod w.2 = b
  rcases F.eq_empty_or_nonempty with f|⟨w,t⟩
  · change F.card ≤ _
    simp [f]
  have h := (mem_filter.mp t).2.2
  obtain ⟨_,d,e⟩ := bounded p (mem_product.mp (mem_filter.mp t).1).2
  rw [h] at d e
  have u : (b:ℝ) ≤ N^2 := by
    rw [sq]
    exact (Nat.cast_le.mpr e).trans (by rw [Nat.cast_mul];exact mul_self_le_mul_self (by positivity) v)
  apply le_trans _ (Nat.le_floor (n.div b d u))
  apply card_le_card_of_injOn (fun w => w.2.1)
  · intro y i
    exact Nat.mem_divisors.mpr ⟨⟨y.2.2,(mem_filter.mp i).2.2.symm⟩,by omega⟩
  intro y i z j k
  obtain ⟨a,c,g⟩ := mem_filter.mp i
  obtain ⟨_,q,f⟩ := mem_filter.mp j
  have zpos := (bounded p (mem_product.mp a).2).1
  unfold prod at g f
  change y.2.1 = z.2.1 at k
  rw [←k] at f
  exact Prod.ext (c.trans q.symm) (Prod.ext k (Nat.eq_of_mul_eq_mul_left zpos (g.trans f.symm)))

theorem shell_le (n : Room N) (p : 1 ≤ l) (v : (r:ℝ) ≤ N) (h : ℕ) :
    ((shell l r h).card:ℝ) ≤ 2*slack N*(r:ℝ)^2 := by
  have b : (shell l r h).card ≤ (2*⌊slack N⌋₊)*(factors l r).card := by
    apply card_le_mul_card_image_of_maps_to
      (fun w i => (mem_product.mp (mem_filter.mp i).1).1)
    intro x _
    let F (b : ℕ) := (allPairs l r).filter fun w => w.1 = x ∧ prod w.2 = b
    rw [two_mul]
    apply le_trans _ (Nat.add_le_add (same n p v x (prod x+h)) (same n p v x (prod x-h)))
    apply le_trans _ (card_union_le (F (prod x+h)) (F (prod x-h)))
    apply card_le_card
    intro w i
    obtain ⟨a,rfl⟩ := mem_filter.mp i
    obtain ⟨t,g⟩ := mem_filter.mp a
    unfold gap at g
    apply mem_union.mpr
    have e : prod w.2 = prod w.1 + h ∨ prod w.2 = prod w.1 - h := by omega
    exact e.imp (fun i => mem_filter.mpr ⟨t,rfl,i⟩) (fun i => mem_filter.mpr ⟨t,rfl,i⟩)
  have z : (factors l r).card ≤ r*r := by
    unfold factors
    rw [card_product,Nat.card_Icc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have k := Nat.cast_le (α := ℝ) |>.mpr (b.trans (Nat.mul_le_mul_left _ z))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,←sq] at k
  have y : 0 ≤ slack N := (by norm_num : (0:ℝ) ≤ 200).trans n.big
  exact k.trans (by gcongr;exact Nat.floor_le y)

#print axioms bounded
#print axioms same
#print axioms shell_le
end LocalLegendre.RunShiftGrid
