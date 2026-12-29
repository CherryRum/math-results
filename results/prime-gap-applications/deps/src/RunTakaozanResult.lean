import RunTakaozanUpper
noncomputable section
namespace LocalLegendre.RunTakaozan
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (Fits band count scale first second length mass)


theorem upper (g : Fits n F K d a b) :
    d*sumPairs n F a b≤ mass n F d a (b+pad n F d)+
      d*(d*((n:ℝ)*(scale F K*d:ℕ)*(log n)^2)) := by
  let T := (pool n F).filter fun p => p+d≤ n
  have s : T⊆pool n (2*F) := by
    intro p i
    obtain ⟨j,l⟩ := mem_filter.mp (mem_filter.mp i).1
    obtain ⟨r,h⟩ := mem_Ioc.mp j
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨lt_of_le_of_lt (Nat.div_le_div_left (by omega : F≤2*F) g.cut) r,h⟩,l⟩
  rw [sumPairs,←sum_filter_add_sum_filter_not (pool n F) (fun p => p+d≤ n),mul_add]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (fringe g) (Nat.cast_nonneg _))
  rw [←identity g.cut g.room,mul_sum]
  apply le_trans (b:=∑p∈T,slide n F d a (b+pad n F d) p)
  · exact sum_le_sum fun _ i => upperColumn g.cut (mem_filter.mp i).1 g.upper (mem_filter.mp i).2 a
  exact sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sum_nonneg fun _ _ => crossNonneg _ _ _ _

#print axioms upper
end LocalLegendre.RunTakaozan
