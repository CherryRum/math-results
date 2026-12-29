import RunSaromaResult
noncomputable section
namespace LocalLegendre.RunUtonai
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (band count first second length mass Fits scale)
variable {G Z : ℕ → ℝ}

open RunSaroma (meanLine raw)
variable {V₁ : Finset ℕ}


def cols (n F a b q : ℕ) :=
  (band n F).filter fun i => a< i*q ∧ i*q≤ b
def column (n F a b q : ℕ) := ∑i∈cols n F a b q,(i:ℝ)
def row (a b i : ℕ) := (Ioc (a/i) (b/i)).filter Nat.Prime

theorem member (p : 0< i) :
    q∈row a b i ↔ q.Prime ∧ a< i*q ∧ i*q≤ b := by
  rw [row,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul p,Nat.le_div_iff_mul_le p,mul_comm q]
  tauto

theorem swap (n F a b : ℕ) (V₁ : Finset ℕ) :
    log n*(∑q∈V₁,column n F a b q)=
      ∑i∈band n F,(i:ℝ)*((V₁.filter (fun q => a< i*q ∧ i*q≤ b)).card:ℝ)*log n := by
  unfold column cols
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  ring

theorem lower (n F a b : ℕ)
    (u : ∀q∈V₁,q.Prime) :
    log n*(∑q∈V₁,column n F a b q)≤ meanLine n F a b := by
  rw [swap n F a b,meanLine]
  apply sum_le_sum
  intro i j
  have z : 0< i := (Nat.zero_le _).trans_lt (mem_Ioc.mp j).1
  have s : V₁.filter (fun q => a< i*q ∧ i*q≤ b)⊆row a b i := by
    intro q h
    exact (member z).mpr ⟨u q (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  rw [raw,RunYakushidake.second,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card s))
    (Nat.cast_nonneg _)) (log_natCast_nonneg n)

theorem upper
    (u : ∀i∈band n F,row a b i⊆V₁) :
    meanLine n F a b≤ log n*(∑q∈V₁,column n F a b q) := by
  rw [swap n F a b,meanLine]
  apply sum_le_sum
  intro i j
  have z : 0< i := (Nat.zero_le _).trans_lt (mem_Ioc.mp j).1
  have s : row a b i⊆V₁.filter (fun q => a< i*q ∧ i*q≤ b) :=
    fun q h => mem_filter.mpr ⟨u i j h,((member z).mp h).2⟩
  rw [raw,RunYakushidake.second,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card s))
    (Nat.cast_nonneg _)) (log_natCast_nonneg n)

#print axioms member
#print axioms swap
#print axioms lower
#print axioms upper
end LocalLegendre.RunUtonai
