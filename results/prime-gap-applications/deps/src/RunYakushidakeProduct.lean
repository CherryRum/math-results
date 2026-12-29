import RunYakushidakeColumns
noncomputable section
namespace LocalLegendre.RunYakushidake
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}


theorem floorCost (j : i≤ n) (p : 0< i) :
    |(i:ℝ)*length a b i-((b:ℝ)-a)|≤ n := by
  have e (x : ℕ) : (i:ℝ)*(x/i:ℕ)≤ x ∧ (x:ℝ)≤(i:ℝ)*((x/i:ℕ)+1:ℝ) := by
    constructor
    · exact_mod_cast Nat.mul_div_le x i
    · have y := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self (x/i))
      rw [Nat.succ_eq_add_one,mul_comm] at y
      exact_mod_cast y.le
  unfold length
  rw [abs_le]
  constructor <;> linarith only [(e a).1,(e a).2,(e b).1,(e b).2,(Nat.cast_le (α:=ℝ)).mpr j]

theorem expand (g : Fits n F K d a b) (j : i∈band n F)
    (p q : ℝ) :
    |(i:ℝ)*p*q-d*((b:ℝ)-a)|≤
    n*(|p-d| * |q-length a b i|+scale F K*d*|p-d|+d*|q-length a b i|+d) := by
  obtain ⟨t,u,_⟩ := domain g j
  have l : 0≤ length a b i := sub_nonneg.mpr (Nat.cast_le.mpr (ratio g j).2.1)
  have v : length a b i≤(scale F K:ℝ)*d :=
    sub_le_iff_le_add'.mpr (by exact_mod_cast quotient g j)
  have y : (i:ℝ)≤ n := by exact_mod_cast u
  have m : |p*q-d*length a b i|≤
      |p-d| * |q-length a b i|+scale F K*d*|p-d|+d*|q-length a b i| := by
    rw [show p*q-d*length a b i=(p-d)*(q-length a b i)+length a b i*(p-d)+
      d*(q-length a b i) by ring]
    apply le_trans (abs_add_le _ _)
    apply add_le_add (le_trans (abs_add_le _ _) _) _
    · rw [abs_mul,abs_mul,abs_of_nonneg l]
      gcongr
    · rw [abs_mul,Nat.abs_cast]
  have h := abs_add_le ((i:ℝ)*(p*q-d*length a b i))
    (d*(i*length a b i-((b:ℝ)-a)))
  rw [abs_mul,Nat.abs_cast,abs_mul,Nat.abs_cast,show
    (i:ℝ)*(p*q-d*length a b i)+d*(i*length a b i-((b:ℝ)-a))=i*p*q-d*(b-(a:ℝ)) by ring] at h
  linarith only [h,mul_le_mul y m (abs_nonneg _) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (floorCost (a:=a) (b:=b) u t) (Nat.cast_nonneg (α:=ℝ) d)]

#print axioms floorCost
#print axioms expand
end LocalLegendre.RunYakushidake
