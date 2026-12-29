import RunNantaisanMap
noncomputable section
namespace LocalLegendre.RunNantaisan
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (Fits band count scale first second length)

open RunTakaozan (pad sumPairs)


open RunTakaozan (pool cross)
variable {m₁ : ℕ}


theorem cell (e : n^2≤ a) (u : p∈pool n F) :
    cross n a b p=
      ∑m∈central n F a b with m.minFac=p,(m:ℝ)*unit m*(log n)^2 := by
  have j := (mem_filter.mp u).2.pos
  rw [show cross n a b p=∑_q∈column a b p,(p:ℝ)*(log n)^2 by
    rw [cross,sum_const,nsmul_eq_mul,RunYakushidake.count,column];ring]
  apply sum_bij (fun q _ => p*q)
  · exact fun q h => mem_filter.mpr (product e u h)
  · exact fun q _ r _ t => Nat.eq_of_mul_eq_mul_left j t
  · intro m t
    obtain ⟨k,r⟩ := mem_filter.mp t
    obtain ⟨_,h,x⟩ := inverse k
    rw [r] at h x
    exact ⟨_,h,x⟩
  intro q t
  have s := ((inside (mem_filter.mp u).2).mp t).2.2.pos
  rw [unit,(product e u t).2,mul_div_cancel₀ _ (by positivity)]

theorem equality (e : n^2≤ a) (b F : ℕ) :
    sumPairs n F a b=∑m∈central n F a b,(m:ℝ)*unit m*(log n)^2 := by
  rw [sumPairs,←sum_fiberwise_of_maps_to (g:=Nat.minFac) (t:=pool n F)
    (fun _ j => (inverse j).1)]
  exact sum_congr rfl fun _ i => cell e i

theorem bounds (e : n^2≤ a) (b F : ℕ) :
    (n:ℝ)^2*(total (central n F a b)*(log n)^2)≤ sumPairs n F a b ∧
    sumPairs n F a b≤ b*(total (central n F a b)*(log n)^2) := by
  have i (m : ℕ) (v : m∈central n F a b) :
      (n:ℝ)^2*unit m*(log n)^2≤(m:ℝ)*unit m*(log n)^2 ∧
      (m:ℝ)*unit m*(log n)^2≤ b*unit m*(log n)^2 := by
    obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp v).1).1
    have s := e.trans l.le
    have p : 0≤ unit m := by unfold unit;positivity
    constructor <;> gcongr
    exact_mod_cast s
  rw [equality e,total,←mul_assoc,←mul_assoc,mul_sum,mul_sum,sum_mul,sum_mul]
  exact ⟨sum_le_sum fun m v => (i m v).1,sum_le_sum fun m v => (i m v).2⟩

theorem base (e : n^2≤ a) (b F : ℕ) :
    sumPairs n F a b≤ b*(amount a b*(log n)^2) := by
  apply le_trans (bounds e b F).2
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by unfold unit;positivity

#print axioms cell
#print axioms equality
#print axioms bounds
#print axioms base
end LocalLegendre.RunNantaisan
