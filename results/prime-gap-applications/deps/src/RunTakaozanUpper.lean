import RunTakaozanLower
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


theorem crossNonneg (n a b i : ℕ) : 0≤ cross n a b i := by unfold cross count;positivity

theorem upperColumn (f : 0<F) (p₁ : p∈pool n F) (h : b≤2*n^2)
    (k : p+d≤ n) (a : ℕ) :
    d*cross n a b p≤ slide n F d a (b+pad n F d) p := by
  have t := (mem_filter.mp p₁).2.pos
  have u (i : ℕ) (j : i∈spine n F d p) :
      cross n a b p≤ cross n a (b+pad n F d) i := by
    obtain ⟨l,r⟩ := mem_Ico.mp (span n F d p j)
    have z : (p:ℝ)≤1*i := by rw [one_mul];exact_mod_cast l
    rw [←one_mul (cross n a (b+pad n F d) i)]
    apply compare (t.trans_le l) t z
    intro q _ x y
    have a₁ := smallQ f (mem_filter.mp p₁).1 h y
    unfold pad
    exact ⟨x.trans_le (Nat.mul_le_mul_right _ l),
      by linarith only [y,Nat.mul_le_mul_right q r.le,Nat.mul_le_mul_right d a₁]⟩
  have z := sum_le_sum u
  rw [sum_const,nsmul_eq_mul,full p₁ k,Nat.card_Ico,Nat.add_sub_cancel_left] at z
  unfold slide
  rw [full p₁ k]
  exact z

theorem fringe (g : Fits n F K d a b) :
    (∑p∈pool n F with ¬p+d≤ n,cross n a b p)≤
    d*((n:ℝ)*(scale F K*d:ℕ)*(log n)^2) := by
  let T := (pool n F).filter (fun p => ¬p+d≤ n)
  have s : T⊆Ioc (n-d) n := by
    intro p i
    obtain ⟨j,l⟩ := mem_filter.mp i
    have r := (mem_filter.mp j).2.pos
    have y := (mem_Ioc.mp (mem_filter.mp j).1).2
    exact mem_Ioc.mpr ⟨by omega,y⟩
  have c := card_le_card s
  rw [Nat.card_Ioc] at c
  have v : T.card≤ d := by omega
  have h (p : ℕ) (i : p∈T) : cross n a b p≤(n:ℝ)*(scale F K*d:ℕ)*(log n)^2 := by
    have j := (mem_filter.mp (mem_filter.mp i).1).1
    have y := (mem_Ioc.mp j).2
    have q := RunYakushidake.quotient g j
    have b₁ : ((Ioc (a/p) (b/p)).filter Nat.Prime).card≤ scale F K*d := by
      apply le_trans (card_le_card (filter_subset _ _))
      rw [Nat.card_Ioc]
      omega
    unfold cross count
    gcongr
  apply le_trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v) (by positivity)

#print axioms crossNonneg
#print axioms upperColumn
#print axioms fringe
end LocalLegendre.RunTakaozan
