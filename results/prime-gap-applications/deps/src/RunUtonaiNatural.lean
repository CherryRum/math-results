import RunUtonaiSwitch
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


theorem cover (p : 0< q) : cols n F a b q⊆Ioc (a/q) (b/q) := by
  intro i j
  obtain ⟨x,y⟩ := (mem_filter.mp j).2
  exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul p).mpr x,(Nat.le_div_iff_mul_le p).mpr y⟩

theorem inside (f : 0<F) (p : 0< q) (l : n^2≤ a) (r : b≤ n*q) (t : q≤F*n) :
    cols n F a b q=Ioc (a/q) (b/q) := by
  refine Subset.antisymm (cover p) ?_
  intro i j
  obtain ⟨s,h⟩ := mem_Ioc.mp j
  have u := (Nat.div_lt_iff_lt_mul p).mp s
  have v := (Nat.le_div_iff_mul_le p).mp h
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul f).mpr ?_,
    Nat.le_of_mul_le_mul_right (v.trans r) p⟩,u,v⟩
  have k : n*n< i*F*n := by
    linarith only [l,u,Nat.mul_le_mul_left i t]
  exact lt_of_mul_lt_mul_right k (Nat.zero_le n)

theorem upperSum (p : 0< q) (o : a≤ b) :
    q*column n F a b q≤ b*length a b q := by
  have e (i) (j : i∈cols n F a b q) : (q:ℝ)*i≤ b := by
    rw [mul_comm];exact_mod_cast (mem_filter.mp j).2.2
  have t := sum_le_sum e
  rw [←mul_sum,sum_const,nsmul_eq_mul] at t
  have s := card_le_card (cover (n:=n) (F:=F) (a:=a) (b:=b) p)
  rw [Nat.card_Ioc] at s
  rw [RunYakushidake.length,←Nat.cast_sub (Nat.div_le_div_right o),mul_comm (b:ℝ)]
  exact t.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s) (Nat.cast_nonneg _))

theorem lowerSum (f : 0<F) (p : 0< q) (l : n^2≤ a) (o : a≤ b) (r : b≤ n*q) (t : q≤F*n) :
    a*length a b q≤ q*column n F a b q := by
  have e (i) (j : i∈cols n F a b q) : (a:ℝ)≤ q*i := by
    rw [mul_comm];exact_mod_cast (mem_filter.mp j).2.1.le
  have j := sum_le_sum e
  rw [sum_const,nsmul_eq_mul,←mul_sum,inside f p l r t,Nat.card_Ioc,
    Nat.cast_sub (Nat.div_le_div_right o),mul_comm _ (a:ℝ)] at j
  rw [column,inside f p l r t]
  exact j

#print axioms cover
#print axioms inside
#print axioms upperSum
#print axioms lowerSum
end LocalLegendre.RunUtonai
