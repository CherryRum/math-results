import RunTakaozanSlide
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


def pad (n F d : ℕ) := 2*F*n*d

theorem compare (t : 0< p) (u : 0< i) (z : (i:ℝ)≤C*p)
    (e : ∀q : ℕ,q.Prime → a< i*q → i*q≤ b → U< p*q ∧ p*q≤V) (n : ℕ) :
    cross n a b i≤C*cross n U V p := by
  have s : (Ioc (a/i) (b/i)).filter Nat.Prime⊆(Ioc (U/p) (V/p)).filter Nat.Prime := by
    intro q j
    obtain ⟨l,h⟩ := mem_filter.mp j
    rw [mem_Ioc,Nat.div_lt_iff_lt_mul u,Nat.le_div_iff_mul_le u,mul_comm q i] at l
    apply mem_filter.mpr
    rw [mem_Ioc,Nat.div_lt_iff_lt_mul t,Nat.le_div_iff_mul_le t,mul_comm q p]
    exact ⟨e q h l.1 l.2,h⟩
  unfold cross count
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul z (Nat.cast_le.mpr (card_le_card s))
    (by positivity) ((Nat.cast_nonneg _).trans z)) (by positivity)

theorem smallQ (f : 0<F) (j : i∈band n F) (h : b≤2*n^2) (t : i*q≤ b) :
    q≤2*F*n := by
  obtain ⟨k,u⟩ := mem_Ioc.mp j
  have v := (Nat.div_lt_iff_lt_mul f).mp k
  have p := (Nat.zero_le _).trans_lt k
  apply le_of_mul_le_mul_right _ p
  linarith only [t,h,Nat.mul_le_mul_left (2*n) v.le]

theorem lowerColumn (f : 0<F) (p₁ : p∈pool n (2*F)) (h : b≤2*n^2)
    (e : 0≤η) (v : 2*(F:ℝ)*d≤η*n) (a : ℕ) :
    slide n F d (a+pad n F d) b p≤ d*((1+η)*cross n a b p) := by
  have t := (mem_filter.mp p₁).2.pos
  have r := (Nat.div_lt_iff_lt_mul (by positivity : 0<2*F)).mp
    (mem_Ioc.mp (mem_filter.mp p₁).1).1
  have d₁ : (d:ℝ)≤η*p := by
    apply le_of_mul_le_mul_left _ (show 0<2*(F:ℝ) by positivity)
    linarith only [v,mul_le_mul_of_nonneg_left
      (show (n:ℝ)≤ p*(2*(F:ℝ)) by exact_mod_cast r.le) e]
  have u (i : ℕ) (j : i∈spine n F d p) :
      cross n (a+pad n F d) b i≤(1+η)*cross n a b p := by
    obtain ⟨l,k⟩ := mem_Ico.mp (span n F d p j)
    have i₁ := t.trans_le l
    have k₁ : (i:ℝ)≤(p:ℝ)+d := by exact_mod_cast k.le
    apply compare t i₁ (by linarith only [k₁,d₁])
    intro q _ x y
    have a₁ := smallQ f (mem_filter.mp j).1 h y
    unfold pad at x
    exact ⟨by linarith only [x,Nat.mul_le_mul_right q k.le,Nat.mul_le_mul_right d a₁],
      (Nat.mul_le_mul_right q l).trans y⟩
  apply le_trans (sum_le_sum u)
  rw [sum_const,nsmul_eq_mul]
  have s := card_le_card (span n F d p)
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at s
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s) (by unfold cross count;positivity)

theorem lower (f : 0<F) (t : 2*F*d≤ n) (h : b≤2*n^2)
    (e : 0≤η) (v : 2*(F:ℝ)*d≤η*n) (a : ℕ) :
    mass n F d (a+pad n F d) b≤ d*((1+η)*sumPairs n (2*F) a b) := by
  rw [←identity f t,sumPairs,mul_sum,mul_sum]
  exact sum_le_sum fun _ u => lowerColumn f u h e v a

#print axioms compare
#print axioms smallQ
#print axioms lowerColumn
#print axioms lower
end LocalLegendre.RunTakaozan
